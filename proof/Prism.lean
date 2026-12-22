import Boundary
import Meaning

/-! A three-element chain times an even Boolean cube. Encode an
    antichain by one middle layer and two copies of the adjacent layer. -/
namespace Prism
open Handoff Cube Family Classical
noncomputable section

def short (m : Nat) (f : Word) := (key (2*m) f).count true = m

theorem lower_exists (m : Nat) (f : Word) (l : ¬short m f) :
    ∃ g, key (2*m) f = key (2*m) g ∧ weight (2*m) g = m-1 := by
  have := bounds (2*m) f
  unfold short at l
  exact extend_rank _ _ _ (by omega) (by omega)

def lower (m : Nat) (f : Word) (l : ¬short m f) :=
  address (2*m) (choose (lower_exists m f l))

theorem lower_lt {m : Nat} {f : Word} (l : ¬short m f) :
    lower m f l < bin (2*m) (m-1) := by
  have h := rank_lt (2*m) (choose (lower_exists m f l))
  rw [(choose_spec (lower_exists m f l)).2] at h
  exact h

theorem same_lower {m : Nat} {f g : Word} {l : ¬short m f} {k : ¬short m g}
    (eq : lower m f l = lower m g k) : key (2*m) f = key (2*m) g := by
  have a := choose_spec (lower_exists m f l)
  have b := choose_spec (lower_exists m g k)
  rw [a.1,b.1]
  exact key_prefix _ (rank_inj (a.2.trans b.2.symm) eq)

def code (m t : Nat) (f : Word) :=
  if h : short m f ∨ t=1 then color (2*m) f
  else bin (2*m) m + (if t=0 then 0 else bin (2*m) (m-1)) +
    lower m f (fun a => h (Or.inl a))

theorem mid_lt (m : Nat) (f : Word) : color (2*m) f < bin (2*m) m := by
  have := color_lt (2*m) f
  rwa [show 2*m/2=m by omega] at this

theorem code_lt (m t : Nat) (f : Word) :
    code m t f < bin (2*m) m + 2*bin (2*m) (m-1) := by
  unfold code
  split
  · exact Nat.lt_of_lt_of_le (mid_lt _ _) (by omega)
  · rename_i h
    have := lower_lt (m:=m) (f:=f) (fun a => h (Or.inl a))
    split <;> omega

theorem same_code {m t u : Nat} {f g : Word} (a : t≤2) (b : u≤2)
    (eq : code m t f = code m u g) :
    key (2*m) f = key (2*m) g ∧ (t=u ∨ weight (2*m) f = weight (2*m) g) := by
  unfold code at eq
  have x := mid_lt m f
  have y := mid_lt m g
  by_cases h : short m f ∨ t=1 <;> by_cases k : short m g ∨ u=1
  · rw [dif_pos h,dif_pos k] at eq
    have c := same_chain eq
    refine ⟨c,?_⟩
    unfold short at h k
    have p := bounds (2*m) f
    have q := bounds (2*m) g
    rw [c] at p h
    omega
  · rw [dif_pos h,dif_neg k] at eq; omega
  · rw [dif_neg h,dif_pos k] at eq; omega
  · rw [dif_neg h,dif_neg k] at eq
    have s := lower_lt (m:=m) (f:=f) (fun z => h (Or.inl z))
    have v := lower_lt (m:=m) (f:=g) (fun z => k (Or.inl z))
    have e : t=u := by split at eq <;> split at eq <;> omega
    subst u
    exact ⟨same_lower (Nat.add_left_cancel eq),Or.inl rfl⟩

/-- Split the old rows into two pairs by the value of anchor zero.
    Inside one pair, allow a downward change, preservation, or an upward
    change. Outside it keep the old bits. -/
def Profile (T U : Table) (t : Bool) (i q : Nat) : Prop :=
  q≤2 ∧ ∀ j, j<4 → twist U (T 0) j i =
    (if T j 0 = t ∧ q ≠ 1 then decide (q=2) else norm T j i)

def member (T U : Table) (last : Nat) (t : Bool) (i : Nat) :=
    Leaf last i ∧ ∃ q, Profile T U t i q

theorem fits_on {T U : Table} {last m : Nat} (t : Bool) (lo : 2≤last)
    (old : Stage T 4 0 last) (L : Nat → Prop)
    (new : ∀ i j, i<j → j≤last → L i → L j → Covers U (4+2*m) i j) :
    Fits (fun i => member T U last t i ∧ L i) (bin (2*m) m + 2*bin (2*m) (m-1)) := by
  let P := member T U last t
  let V := twist U (T 0)
  let f := fun i => tail V 4 i
  let q := fun i => if h : P i then choose h.2 else 0
  have ok (i) (h : P i) : Profile T U t i (q i) := by
    simpa [q,h] using choose_spec h.2
  have lock := (next_lock (initial T last) (normalized_stage old) lo (by omega)).2
  have sep (a b) (ha : P a) (hb : P b) (la : L a) (lb : L b) (ne : a≠b)
      (le : q a ≤ q b) (eq : key (2*m) (f a) = key (2*m) (f b))
      (small : weight (2*m) (f a) ≤ weight (2*m) (f b)) : False := by
    have event : ∃ j, j<4+2*m ∧ V j a = true ∧ V j b = false := by
      by_cases l : a<b
      · exact twist_covers (T 0) (new a b l hb.1.2 la lb) true false
      obtain ⟨j,lj,x,y⟩ := twist_covers (T 0) (new b a (by omega) ha.1.2 lb la) false true
      exact ⟨j,lj,y,x⟩
    obtain ⟨j,lj,x,y⟩ := event
    by_cases h : j<4
    · have aok := ok _ ha
      have bok := ok _ hb
      have tie := lock a b ha.1.1 ha.1.2 hb.1.1 hb.1.2 j h
      unfold V at x y
      rw [aok.2 j h,tie] at x
      rw [bok.2 j h] at y
      have := aok.1
      have := bok.1
      split at x <;> split at y <;> grind
    · have m1 := chain_order eq small (j-4) (by omega)
      simp [f,tail,Nat.add_sub_of_le (by omega : 4≤j),x,y] at m1
  refine ⟨fun i => code m (q i) (f i),fun _ _ => code_lt _ _ _,?_⟩
  rintro i j ⟨hi,li⟩ ⟨hj,lj⟩ e
  by_cases z : i=j
  · exact z
  obtain ⟨a,b⟩ := same_code (ok _ hi).1 (ok _ hj).1 e
  rcases Nat.le_total (q i) (q j) with x|x
  · by_cases l : weight (2*m) (f i) ≤ weight (2*m) (f j)
    · exact False.elim (sep i j hi hj li lj z x a l)
    · exact False.elim (sep j i hj hi lj li (Ne.symm z) (by omega) a.symm (by omega))
  · by_cases l : weight (2*m) (f j) ≤ weight (2*m) (f i)
    · exact False.elim (sep j i hj hi lj li (Ne.symm z) x a.symm l)
    · exact False.elim (sep i j hi hj li lj z (by omega) a (by omega))
theorem fits {T U : Table} {last m : Nat} (t : Bool) (lo : 2≤last)
    (old : Stage T 4 0 last) (new : Complete U (4+2*m) last) :
    tally (member T U last t) (last+1) ≤ bin (2*m) m + 2*bin (2*m) (m-1) := by
  apply count_of_slots
  simpa only [and_true] using fits_on (U:=U) (m:=m) t lo old (fun _ => True)
    (fun i j l h _ _ => new i j l h)


end
end Prism
