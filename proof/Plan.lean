import Forgetting

/- Optional exploration after the freeze. -/
namespace Handoff

local instance pairForall {α β : Type} (p : α × β → Prop)
    [h : Decidable (∀ a b, p (a,b))] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p (a,b)) ⟨fun f ⟨a,b⟩ => f a b, fun f a b => f (a,b)⟩

def compatible (x y : Quad) : Bool :=
  higher x y && higher y x && ((x.1 && y.1) || (x.2.1 && y.2.1) ||
    (x.2.2.1 && y.2.2.1) || (x.2.2.2 && y.2.2.2))

def colors (a b : Quad) : List Quad :=
  let bits := [false,true]
  let all := bits.flatMap fun i => bits.flatMap fun j =>
    bits.flatMap fun k => bits.map fun l => (i,j,k,l)
  all.filter fun x => compatible a x && compatible b x

def slot (a b x : Quad) := (colors a b).idxOf x

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem slots : ∀ a b x : Quad, compatible a b → compatible a x → compatible b x →
    slot a b x < 3 ∧ (colors a b)[slot a b x]? = some x := by
  decide +kernel

theorem strip {T : Table} {a b : Nat} (h : Covers T 5 a b) :
    compatible (quad (norm T) 1 a) (quad (norm T) 1 b) := by
  have cov := norm_covers h
  have tie : Tied (norm T) 1 a b := by
    intro r hr
    have : r = 0 := by omega
    subst r
    simp [norm]
  obtain ⟨r,l,ha,hb⟩ := cov false true
  obtain ⟨s,k,hx,hy⟩ := cov true true
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨rise4 (by decide) tie (cov true false), rise4 (by decide)
      (show Tied (norm T) 1 b a from fun i hi => (tie i hi).symm) ⟨r,l,hb,ha⟩⟩,?_⟩
  have ns : s ≠ 0 := by intro e; subst s; simp [norm] at hx
  have poss : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases poss with e|e|e|e <;> subst s <;> simp [quad,tri,hx,hy]

theorem five_lower {T : Table} {n : Nat} (old : Stage T 5 0 8)
    (full : Complete T n 8) : 8 ≤ n := by
  apply Classical.byContradiction
  intro bad
  let U := norm T
  let a := quad U 1 0
  let b := quad U 1 1
  let c (i : Nat) := quad U 1 (2+i)
  have ht (i) (hi : i ≤ 6) :
      slot a b (c i) < 3 ∧ (colors a b)[slot a b (c i)]? = some (c i) := by
    have z := old.2 (2+i) (by omega) (by omega)
    exact slots _ _ _ (strip old.1) (strip z.1) (strip z.2)
  let f (i : Nat) := 2 * slot a b (c i) + (U 5 (2+i)).toNat
  apply pigeon 6 f
  · intro i hi
    have lo := (ht i hi).1
    unfold f
    cases U 5 (2+i) <;> simp [Bool.toNat] <;> omega
  · intro i j lt hi same
    have z : slot a b (c i) = slot a b (c j) ∧ U 5 (2+i) = U 5 (2+j) := by
      unfold f at same
      cases xx : U 5 (2+i) <;> cases yy : U 5 (2+j) <;>
        simp [xx, yy, Bool.toNat] at same ⊢ <;> omega
    have eq := (ht i (by omega)).2
    rw [z.1,(ht j hi).2] at eq
    have q : c j = c i := Option.some.inj eq
    have tie : Tied U 6 (2+i) (2+j) := by
      intro r hr
      have cases6 : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
      rcases cases6 with e|e|e|e|e|e <;> subst r
      · simp [U,norm]
      · exact congrArg Prod.fst q.symm
      · exact congrArg (fun t : Quad => t.2.1) q.symm
      · exact congrArg (fun t : Quad => t.2.2.1) q.symm
      · exact congrArg (fun t : Quad => t.2.2.2) q.symm
      · exact z.2
    have e : Covers U n (2+i) (2+j) := norm_covers (full _ _ (by omega) (by omega))
    obtain ⟨r,l,x,y⟩ := e true false
    obtain ⟨s,m,v,w⟩ := e false true
    have r6 : ¬r < 6 := by intro h; have := tie r h; simp [x,y] at this
    have s6 : ¬s < 6 := by intro h; have := tie s h; simp [v,w] at this
    have rs : r = s := by omega
    subst s
    simp [x] at v
def planned : Table := mask [367, 145, 146, 292, 72, 480, 284, 252]

theorem planned_ok : Complete planned 8 8 := by
  apply sound
  unfold Check
  decide +kernel

theorem planned_first : Stage planned 5 0 8 := by
  have all : ∀ a b : Fin 9, a.val < 2 → a.val < b.val → ∀ u v : Bool,
      ∃ r : Fin 5, planned r a = u ∧ planned r b = v := by decide +kernel
  have edge (a b : Nat) (ha : a < 2) (hb : b ≤ 8) (h : a < b) : Covers planned 5 a b := by
    intro x y
    obtain ⟨r,p,q⟩ := all ⟨a,by omega⟩ ⟨b,by omega⟩ ha h x y
    exact ⟨r.val,r.isLt,p,q⟩
  exact ⟨edge 0 1 (by omega) (by omega) (by omega),
    fun v l u => ⟨edge _ _ (by omega) u (by omega), edge _ _ (by omega) u (by omega)⟩⟩

end Handoff
