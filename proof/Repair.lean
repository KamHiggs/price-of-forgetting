import Forgetting

/-!
Exploratory extension. The entire inclusion-minimal recall frontier.
A type is addressed by (pair, old symbol) because an optimal old table uses
each of its four rows exactly once per pair. See hits_all in Forgetting.
-/
namespace Handoff

def affected (T U : Table) (a b r : Nat) : Prop :=
  T r a ≠ U r a ∨ T r b ≠ U r b

def Legacy (a b r : Nat) := a < 2 ∧ a < b ∧ b ≤ 8 ∧ r < 4

/-- Every complete eight-row decoder disagrees with the old table in at
    least one old leaf cell, whatever it does with the anchors. -/
theorem must_change {T U : Table} (old : Stage T 4 0 8) (new : Complete U 8 8) :
    ∃ p r, 2 ≤ p ∧ p ≤ 8 ∧ r < 4 ∧ T r p ≠ U r p := by
  apply Classical.byContradiction
  intro bad
  have eq (a r) (l : 2 ≤ a) (u : a ≤ 8) (h : r < 4) : T r a = U r a := by
    apply Classical.byContradiction
    intro neq
    exact bad ⟨a,r,l,u,h,neq⟩
  have lock := (next_lock (initial T 8) (normalized_stage old) (by omega) (by omega)).2
  have same : Block (norm U) 4 2 8 := by
    intro a b la ua lb ub r hr
    unfold norm
    rw [← eq a r la ua hr,← eq b r lb ub hr,← eq a 0 la ua (by omega),
        ← eq b 0 lb ub (by omega)]
    exact lock a b la ua lb ub r hr
  have cannot := seven_need_five (base:=2) (n:=8) same
    (fun a b l u => norm_covers (new a b l u))
  omega

def twist (T : Table) (base : Nat → Bool) : Table := fun r c => T r c ^^ base c

theorem twist_covers {T : Table} {n a b : Nat} (base : Nat → Bool)
    (h : Covers T n a b) : Covers (twist T base) n a b := by
  intro x y
  obtain ⟨r,hr,hx,hy⟩ := h (x ^^ base a) (y ^^ base b)
  refine ⟨r,hr,?_,?_⟩
  · unfold twist; rw [hx]; cases base a <;> cases x <;> rfl
  · unfold twist; rw [hy]; cases base b <;> cases y <;> rfl

theorem equal_after_twist {T : Table} {r : Nat} (hr : r < 4) (old : Stage T 4 0 8) :
    Block (twist T (T r)) 4 2 8 := by
  have lock := (next_lock (initial T 8) (normalized_stage old) (by omega) (by omega)).2
  intro a b la ua lb ub s hs
  have cancel : ∀ i j k : Bool, ((i ^^ k) ^^ (j ^^ k)) = (i ^^ j) := by decide
  have eq := lock a b la ua lb ub
  unfold twist
  rw [← cancel (T s a) (T r a) (T 0 a), ← cancel (T s b) (T r b) (T 0 b)]
  have es := eq s hs; have er := eq r hr; unfold norm at es er; rw [es,er]

/-- Six columns of weight two, in lexicographic order of their supports. -/
def tag (p v : Nat) (j : Nat) : Bool :=
  if v < 2 ∨ v = p then false
  else ([3,5,9,6,10,12][if v < p then v-2 else v-3]?.getD 0).testBit j

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem tag_zero (p v : Nat) (h : v < 2 ∨ v = p) (j : Nat) :
    tag p v j = false := by simp [tag,h]

theorem tag_one (p v : Nat) (hp : 2 ≤ p) (up : p ≤ 8) (hv : 2 ≤ v)
    (uv : v ≤ 8) (ne : v ≠ p) : ∃ j, j < 4 ∧ tag p v j = true := by
  have aux : ∀ i x : Fin 9, 2 ≤ i.val → 2 ≤ x.val → x ≠ i →
      ∃ j : Fin 4, tag i.val x.val j.val = true := by decide +kernel
  obtain ⟨j,d⟩ := aux ⟨p,by omega⟩ ⟨v,by omega⟩ hp hv (fun e => ne (congrArg Fin.val e))
  exact ⟨j.val,j.isLt,d⟩

theorem tag_sep (p v w : Nat) (hp : 2 ≤ p) (up : p ≤ 8) (hv : 2 ≤ v)
    (uv : v ≤ 8) (hw : 2 ≤ w) (uw : w ≤ 8) (ne : v ≠ p) (nw : w ≠ p)
    (d : v ≠ w) : ∃ j, j < 4 ∧ tag p v j = true ∧ tag p w j = false := by
  have aux : ∀ i x y : Fin 9, 2 ≤ i.val → 2 ≤ x.val → 2 ≤ y.val →
      x ≠ i → y ≠ i → x ≠ y →
      ∃ j : Fin 4, tag i.val x.val j.val = true ∧ tag i.val y.val j.val = false := by
    decide +kernel
  obtain ⟨j,out⟩ := aux ⟨p,by omega⟩ ⟨v,by omega⟩ ⟨w,by omega⟩ hp hv hw
    (fun e => ne (congrArg Fin.val e)) (fun e => nw (congrArg Fin.val e)) (fun e => d (congrArg Fin.val e))
  exact ⟨j.val,j.isLt,out⟩

def overlay (S : Table) (p r : Nat) : Table := fun s v =>
  if s < 4 then if s=r ∧ v=p then true else S s v else tag p v (s-4)

theorem overlay_spoke {S : Table} {p r a b : Nat}
    (hp : 2 ≤ p) (zero : ∀ v, S r v = false) (l : a < 2) (h : Covers S 4 a b) :
    Covers (overlay S p r) 8 a b := by
  intro x y
  obtain ⟨s,ls,v,w⟩ := h x y
  by_cases ch : s = r ∧ b = p
  · obtain ⟨rfl,rfl⟩ := ch
    rw [← v,← w,zero,zero]
    exact ⟨4,by omega, by simp [overlay,tag,l],by simp [overlay,tag]⟩
  · have safe : a ≠ p := by omega
    exact ⟨s,by omega,by simp [overlay,ls,safe,v],by simp [overlay,ls,ch,w]⟩

theorem overlay_rise {S : Table} {p r a b : Nat} (hp : 2 ≤ p) (up : p ≤ 8)
    (hr : r < 4) (zero : ∀ v, S r v = false)
    (la : 2 ≤ a) (ua : a ≤ 8) (lb : 2 ≤ b) (ub : b ≤ 8) (ab : a ≠ b) :
    ∃ s, s < 8 ∧ overlay S p r s a = true ∧ overlay S p r s b = false := by
  by_cases pivot : a = p
  · have away : b ≠ p := by omega
    exact ⟨r,by omega,by simp [overlay,hr,pivot],by simp [overlay,hr,away,zero]⟩
  have tagWitness : ∃ j, j < 4 ∧ tag p a j = true ∧ tag p b j = false := by
    by_cases eq : b = p
    · obtain ⟨j,l,u⟩ := tag_one p a hp up la ua pivot
      exact ⟨j,l,u,tag_zero p b (Or.inr eq) _⟩
    · exact tag_sep p a b hp up la ua lb ub pivot eq ab
  obtain ⟨j,l,v,w⟩ := tagWitness
  have lo : ¬4+j < 4 := by omega
  exact ⟨4+j,by omega,by simp [overlay,lo,v],by simp [overlay,lo,w]⟩

theorem overlay_full {S : Table} {p r : Nat} (hp : 2 ≤ p) (up : p ≤ 8) (hr : r < 4)
    (zero : ∀ v, S r v = false) (old : Stage S 4 0 8) (lock : Block S 4 2 8) :
    Complete (overlay S p r) 8 8 := by
  intro a b l m
  by_cases anchor : a < 2
  · apply overlay_spoke hp zero anchor
    by_cases other : b = 1
    · have : a = 0 := by omega
      rw [this,other]
      exact old.1
    have spokes := old.2 b (by omega) m
    rcases (show a = 0 ∨ a = 1 by omega) with e|e
    · subst a; exact spokes.1
    · subst a; exact spokes.2
  have la : 2 ≤ a := by omega
  have ua : a ≤ 8 := by omega
  have lb : 2 ≤ b := by omega
  have same (x : Bool) :
      ∃ t, t < 8 ∧ overlay S p r t a = x ∧ overlay S p r t b = x := by
    obtain ⟨t,lt,one,value⟩ := (old.2 a la ua).1 true x
    have keep : t ≠ r := by intro e; rw [e,zero] at one; contradiction
    have also := (lock a b la ua lb m t lt).symm.trans value
    exact ⟨t,by omega,by simp [overlay,lt,keep,value], by simp [overlay,lt,keep,also]⟩
  intro x y
  cases x <;> cases y
  · exact same false
  · obtain ⟨t,lt,f,g⟩ := overlay_rise hp up hr zero lb m la ua (by omega)
    exact ⟨t,lt,g,f⟩
  · exact overlay_rise hp up hr zero la ua lb m (by omega)
  · exact same true

def repair (T : Table) (p r : Nat) :=
  twist (overlay (twist T (T r)) p r) (T r)

theorem repair_full {T : Table} {p r : Nat} (old : Stage T 4 0 8)
    (hp : 2 ≤ p) (up : p ≤ 8) (hr : r < 4) :
    Complete (repair T p r) 8 8 := by
  have st : Stage (twist T (T r)) 4 0 8 := ⟨twist_covers _ old.1,
    fun v l u => ⟨twist_covers _ (old.2 v l u).1,twist_covers _ (old.2 v l u).2⟩⟩
  have zero : ∀ v, twist T (T r) r v = false := by intro v; simp [twist]
  have ok := overlay_full hp up hr zero st (equal_after_twist hr old)
  exact fun a b l u => twist_covers _ (ok a b l u)

theorem repair_hit (T : Table) (p r s v : Nat) (hs : s < 4) :
    (T s v ≠ repair T p r s v) ↔ s = r ∧ v = p := by
  by_cases ch : s=r ∧ v=p
  · obtain ⟨rfl,rfl⟩ := ch
    simp [repair,overlay,twist,hs]
  · have cancel : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := by decide
    simp only [repair,twist,overlay,if_pos hs,if_neg ch,cancel]
    simp [ch]

theorem repair_types (T : Table) (p r : Nat) (l : 2 ≤ p)
    (a b s : Nat) (h : Legacy a b s) :
    affected T (repair T p r) a b s ↔ b=p ∧ s=r := by
  unfold affected
  rw [repair_hit T p r s a h.2.2.2,repair_hit T p r s b h.2.2.2]
  unfold Legacy at h
  omega

/-- The frontier theorem. For every working eight-symbol upgrade there
    is a constructive single-cell repair whose recalled types are a subset.
    Any monotone cost on recalled old types can therefore be optimized over
    just 7 × 4 candidates. No assumption on symmetry of the old encoder. -/
theorem frontier {T U : Table} (old : Stage T 4 0 8) (new : Complete U 8 8) :
    ∃ p r, 2 ≤ p ∧ p ≤ 8 ∧ r < 4 ∧ Complete (repair T p r) 8 8 ∧
      ∀ a b s, Legacy a b s → affected T (repair T p r) a b s → affected T U a b s := by
  obtain ⟨p,r,l,u,hr,changed⟩ := must_change old new
  refine ⟨p,r,l,u,hr,repair_full old l u hr,?_⟩
  intro a b s h lost
  obtain ⟨e,f⟩ := (repair_types T p r l a b s h).mp lost
  exact Or.inr (by rw [e,f]; exact changed)

end Handoff
