import Chains
import Repair

/-! Extension to arbitrary even suffixes. Capacity and realization are
    expressed as injections into the two relevant Pascal layers. -/
namespace Family
open Handoff
open Cube

abbrev Leaf (last i : Nat) := 2 ≤ i ∧ i ≤ last

/-- A slot assignment is a witness of an upper bound on cardinality. -/
def Fits (P : Nat → Prop) (b : Nat) :=
  ∃ f : Nat → Nat, (∀ i, P i → f i < b) ∧
    ∀ i j, P i → P j → f i = f j → i = j

def tail (T : Table) (k a : Nat) : Word := fun j => T (k+j) a
def col (T : Table) (a : Nat) : Word := fun j => T j a

theorem after_lock {T : Table} {k r a b : Nat}
    (h : Tied T k a b) (e : ∃ j, j < k+r ∧ T j a = true ∧ T j b = false) :
    ∃ j, j < r ∧ tail T k a j = true ∧ tail T k b j = false := by
  obtain ⟨j,l,p,q⟩ := e
  have ge : k ≤ j := by
    apply Classical.byContradiction
    intro bad
    have := h j (by omega)
    simp [p,q] at this
  exact ⟨j-k,by omega,by simp [tail,Nat.add_sub_of_le ge,p],
    by simp [tail,Nat.add_sub_of_le ge,q]⟩

/-- Arbitrary complete upgrade. All unchanged leaves inject into the
    middle layer. Old anchor entries may change freely in this bound. -/
theorem capacity_on {T U : Table} {last r : Nat} (lo : 2 ≤ last)
    (old : Stage T 4 0 last) (L : Nat → Prop)
    (new : ∀ i j, i<j → j≤last → L i → L j → Covers U (4+r) i j) :
    Fits (fun i => (Leaf last i ∧ ∀ j, j < 4 → T j i = U j i) ∧ L i) (bin r (r/2)) := by
  have lock := (next_lock (initial T last) (normalized_stage old) lo (by omega)).2
  refine ⟨fun i => Cube.color r (tail (norm U) 4 i),fun i _ => Cube.color_lt _ _,?_⟩
  have sep (a b : Nat) (ha : Leaf last a ∧ ∀ j, j < 4 → T j a = U j a)
      (hb : Leaf last b ∧ ∀ j, j < 4 → T j b = U j b) (lt : a < b) (la : L a) (lb : L b) :
      Cube.color r (tail (norm U) 4 a) ≠ Cube.color r (tail (norm U) 4 b) := by
    have tie : Tied (norm U) 4 a b := by
      intro j lj
      unfold norm
      rw [← ha.2 _ lj,← hb.2 _ lj,← ha.2 0 (by omega),← hb.2 0 (by omega)]
      exact lock a b ha.1.1 ha.1.2 hb.1.1 hb.1.2 j lj
    have c := norm_covers (new a b lt hb.1.2 la lb)
    obtain ⟨j,l,v,w⟩ := c false true
    exact Cube.distinct (after_lock tie (c true false))
      (after_lock (show Tied (norm U) 4 b a from fun i hi => (tie i hi).symm) ⟨j,l,w,v⟩)
  intro i j hi hj eq
  by_cases x : i < j
  · exact False.elim (sep _ _ hi.1 hj.1 x hi.2 hj.2 eq)
  by_cases y : j < i
  · exact False.elim (sep _ _ hj.1 hi.1 y hj.2 hi.2 eq.symm)
  omega

theorem capacity {T U : Table} {last r : Nat} (lo : 2 ≤ last)
    (old : Stage T 4 0 last) (new : Complete U (4+r) last) :
    Fits (fun i => Leaf last i ∧ ∀ j, j < 4 → T j i = U j i) (bin r (r/2)) := by
  simpa only [and_true] using capacity_on (U:=U) (r:=r) lo old (fun _ => True)
    (fun i j l h _ _ => new i j l h)

theorem mono {n : Nat} {f g : Word}
    (h : ∀ i, i<n → f i = true → g i = true) :
    weight n f ≤ weight n g ∧ (weight n f = weight n g → ∀ i, i<n → f i = g i) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    obtain ⟨l,e⟩ := ih (fun i hi => h i (by omega))
    have cur := h n (by omega)
    have now : (f n).toNat ≤ (g n).toNat := by
      cases a : f n <;> cases b : g n <;> simp [a,b] at cur ⊢
    simp only [weight]
    refine ⟨by omega,?_⟩
    intro eq i hi
    by_cases top : i=n
    · subst i
      cases a : f n <;> cases b : g n <;> simp [a,b] at now eq ⊢ <;> omega
    exact e (by omega) _ (by omega)

theorem equal_cut {n : Nat} {f g : Word}
    (w : weight n f = weight n g) (diff : ¬(∀ i, i<n → f i = g i)) :
    ∃ i, i<n ∧ f i = true ∧ g i = false := by
  apply Classical.byContradiction
  intro fail
  apply diff
  apply (mono ?_).2 w
  intro i l t
  cases h : g i
  · exact False.elim (fail ⟨i,l,t,h⟩)
  · rfl

theorem complement (n : Nat) (f : Word) :
    weight n (fun i => !f i) + weight n f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x : f n <;> simp [weight,x] <;> omega

theorem balanced {n : Nat} {T : Table} {a b : Nat}
    (wa : weight n (col T a)*2 = n) (wb : weight n (col T b)*2 = n)
    (ne : ¬(∀ i, i<n → T i a = T i b))
    (agree : ∃ i, i<n ∧ T i a = T i b) : Covers T n a b := by
  let f := col T a
  let g := col T b
  have w : weight n f = weight n g := by unfold f g; omega
  have dw : weight n (fun i => !f i) = weight n g := by
    have t := complement n f
    change weight n f * 2 = n at wa
    omega
  have different : ¬ (∀ i, i < n → (!f i) = g i) := by
    obtain ⟨i,l,h⟩ := agree
    intro eq
    have z := eq i l
    simp [f,g,col,h] at z
  intro x y
  cases x <;> cases y
  · obtain ⟨i,l,p,q⟩ := equal_cut dw different
    exact ⟨i,l,by simpa [f,col] using p,q⟩
  · obtain ⟨i,l,p,q⟩ := equal_cut w.symm (fun h => ne (fun i l => (h i l).symm))
    exact ⟨i,l,q,p⟩
  · exact equal_cut w ne
  · obtain ⟨i,l,p,q⟩ := equal_cut dw.symm (fun h => different (fun i l => (h i l).symm))
    exact ⟨i,l,by simpa [f,col] using q,p⟩

theorem join_weight (n r : Nat) (T : Table) (i : Nat) :
    weight (n+r) (col T i) = weight n (col T i) + weight r (tail T n i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ,weight,ih]; simp only [weight]
    simp [col,tail,Nat.add_assoc]

def change (S : Table) (p : Nat → Nat) (j i : Nat) :=
  if j = p i then !(S j i) else S j i
def edited (p : Nat → Nat) (i : Nat) := p i < 4
def invert (S : Table) (p : Nat → Nat) (i : Nat) :=
  if p i < 4 then S (p i) i else false

def build (S : Table) (p : Nat → Nat) (tag : Nat → Word) : Table := fun j i =>
  if j < 4 then change S p j i else tag i (j-4) ^^ invert S p i

def Selection (p : Nat → Nat) (last : Nat) :=
  p 0 = 4 ∧ p 1 = 4 ∧ ∀ i, i ≤ last → p i ≤ 4

structure Tags (last m : Nat) (p : Nat → Nat) (tag : Nat → Word) : Prop where
  wt : ∀ i, i ≤ last → weight (2*m) (tag i) = if p i < 4 then m-1 else m
  sep : ∀ i j, Leaf last i → Leaf last j → p i = p j →
    (∀ v, v < 2*m → tag i v = tag j v) → i = j

theorem old_balanced {S : Table} {a b : Nat} (cov : Covers S 4 a b) :
    weight 4 (col S a) = 2 ∧ weight 4 (col S b) = 2 := by
  have twice (f : Word) (k : Bool) (h : ∃ i j, i < 4 ∧ j < 4 ∧ i ≠ j ∧ f i = k ∧ f j = k) :
      (k = true → 2 ≤ weight 4 f) ∧ (k = false → weight 4 f ≤ 2) := by
    obtain ⟨i,j,hi,hj,ne,x,y⟩ := h
    have w : weight 4 f = (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat := by
      simp [weight]
    have aux : ∀ a b c d : Bool, ∀ s t : Fin 4, s ≠ t →
        ([a,b,c,d][s.val]?.getD false = k) → ([a,b,c,d][t.val]?.getD false = k) →
        (k = true → 2 ≤ a.toNat+b.toNat+c.toNat+d.toNat) ∧
        (k = false → a.toNat+b.toNat+c.toNat+d.toNat ≤ 2) := by
      cases k <;> decide +kernel
    have vals (i : Nat) (l : i < 4) :
        [f 0,f 1,f 2,f 3][i]?.getD false = f i := by
      have cs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases cs with e|e|e|e <;> subst i <;> rfl
    rw [w]
    exact aux _ _ _ _ ⟨i,hi⟩ ⟨j,hj⟩ (fun h => ne (congrArg Fin.val h))
      ((vals i hi).trans x) ((vals j hj).trans y)
  have first (k : Bool) : ∃ i j, i < 4 ∧ j < 4 ∧ i ≠ j ∧ S i a = k ∧ S j a = k := by
    obtain ⟨i,l,x,y⟩ := cov k true
    obtain ⟨j,u,d,e⟩ := cov k false
    exact ⟨i,j,l,u,by intro h; subst j; simp [e] at y,x,d⟩
  have second (k : Bool) : ∃ i j, i < 4 ∧ j < 4 ∧ i ≠ j ∧ S i b = k ∧ S j b = k := by
    obtain ⟨i,l,x,y⟩ := cov true k
    obtain ⟨j,u,d,e⟩ := cov false k
    exact ⟨i,j,l,u,by intro h; subst j; simp [d] at x,y,e⟩
  exact ⟨Nat.le_antisymm ((twice _ false (first false)).2 rfl)
      ((twice _ true (first true)).1 rfl),
    Nat.le_antisymm ((twice _ false (second false)).2 rfl)
      ((twice _ true (second true)).1 rfl)⟩

theorem edited_weight (f : Word) (p : Nat) (u : p ≤ 4) (w : weight 4 f = 2) :
    weight 4 (fun j => if j=p then !(f j) else f j) =
      if p < 4 then (if f p then 1 else 3) else 2 := by
  have casesP : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
  rcases casesP with e|e|e|e|e <;> subst p <;>
    simp [weight] at w ⊢ <;> first | assumption | (split <;> simp_all <;> omega)

theorem build_balanced {S : Table} {p : Nat → Nat} {tag : Nat → Word}
    {last m : Nat} (hm : 0 < m) (sel : Selection p last) (tags : Tags last m p tag)
    (old : Stage S 4 0 last) (i : Nat) (hi : i ≤ last) :
    weight (4+2*m) (col (build S p tag) i) * 2 = 4+2*m := by
  have oldw : weight 4 (col S i) = 2 := by
    by_cases h : i=0
    · subst i; exact (old_balanced old.1).1
    by_cases h' : i=1
    · subst i; exact (old_balanced old.1).2
    exact (old_balanced (old.2 i (by omega) hi).1).2
  have front : weight 4 (col (build S p tag) i) =
      weight 4 (fun j => if j=p i then !(col S i j) else col S i j) := by
    apply (Cube.unchanged _ ?_).1
    intro j l
    simp [col,build,l,change]
  have tailEq : tail (build S p tag) 4 i = fun j => tag i j ^^ invert S p i := by
    funext j
    have h : ¬4+j < 4 := by omega
    simp [tail,build,h]
  rw [join_weight,front, edited_weight (col S i) (p i) (sel.2.2 i hi) oldw,tailEq]
  have wt := tags.wt i hi
  have co := complement (2*m) (tag i)
  by_cases cut : p i < 4
  · cases b : S (p i) i <;> simp [col,invert,cut,b] at wt ⊢ <;> first | (rw [show (fun j => tag i j) = tag i from rfl, wt]; omega) | omega
  · simp [invert,cut] at wt ⊢
    rw [show (fun j => tag i j) = tag i from rfl, wt]
    omega


theorem anchor_edge {S : Table} {p : Nat → Nat} {tag : Nat → Word} {a b m : Nat}
    (cov : Covers S 4 a b) (keep : p a = 4)
    (wa : weight (4+2*m) (col (build S p tag) a)*2 = 4+2*m)
    (wb : weight (4+2*m) (col (build S p tag) b)*2 = 4+2*m) :
    Covers (build S p tag) (4+2*m) a b := by
  have entry (x y : Bool) : ∃ j, j < 4+2*m ∧
      ((build S p tag j a = build S p tag j b) ↔ (x=y)) := by
    have witness : ∃ j, j<4 ∧ j ≠ p b ∧ ((S j a = S j b) ↔ x=y) := by
      obtain ⟨u,lu,p1,p2⟩ := cov x y
      obtain ⟨v,lv,q1,q2⟩ := cov (!x) (!y)
      by_cases h : u=p b
      · have ne : v ≠ p b := by
          intro e
          rw [show v=u by omega,p1] at q1
          cases x <;> contradiction
        exact ⟨v,lv,ne,by simp [q1,q2]⟩
      exact ⟨u,lu,h,by rw [p1,p2]⟩
    obtain ⟨j,l,ne,e⟩ := witness
    exact ⟨j,by omega, by simpa [build,change,l,ne,keep,show j ≠ 4 by omega] using e⟩
  apply balanced wa wb
  · intro h
    obtain ⟨i,l,e⟩ := entry false true
    exact Bool.false_ne_true (e.mp (h i l))
  · obtain ⟨i,l,e⟩ := entry true true
    exact ⟨i,l,e.mpr rfl⟩

theorem leaf_edge {S : Table} {p : Nat → Nat} {tag : Nat → Word}
    {a b last m : Nat} (sel : Selection p last) (tags : Tags last m p tag)
    (lock : Block S 4 2 last) (la : 2 ≤ a) (lt : a < b) (ub : b ≤ last)
    (wa : weight (4+2*m) (col (build S p tag) a)*2 = 4+2*m)
    (wb : weight (4+2*m) (col (build S p tag) b)*2 = 4+2*m) :
    Covers (build S p tag) (4+2*m) a b := by
  have same := lock a b la (by omega) (by omega) ub
  apply balanced wa wb
  · intro eq
    have pos : p a = p b := by
      have ha := sel.2.2 a (by omega)
      have hb := sel.2.2 b ub
      by_cases e : p a = p b
      · exact e
      have aux : ∀ i, i<4 → (i=p a ↔ i=p b) := by
        intro i l
        have z := eq i (by omega)
        simp only [build,if_pos l,change,same i l] at z
        by_cases x : i=p a <;> by_cases y : i=p b <;>
          cases u : S i b <;> simp_all
      by_cases x : p a < 4
      · exact (aux _ x).mp rfl
      · exact ((aux _ (show p b < 4 by omega)).mpr rfl).symm
    have inv : invert S p a = invert S p b := by
      unfold invert
      rw [pos]
      split
      · exact same _ (by assumption)
      · rfl
    have te : ∀ j, j < 2*m → tag a j = tag b j := by
      intro j h
      have z := eq (4+j) (by omega)
      cases x : invert S p b <;> simp [build,inv,x,show ¬4+j<4 by omega] at z <;> exact z
    exact (Nat.ne_of_lt lt) (tags.sep a b ⟨la,by omega⟩ ⟨by omega,ub⟩ pos te)
  · have avoid : ∃ i, i<4 ∧ i ≠ p a ∧ i ≠ p b := by
      by_cases x : 0 ≠ p a ∧ 0 ≠ p b
      · exact ⟨0,by omega,x⟩
      by_cases y : 1 ≠ p a ∧ 1 ≠ p b
      · exact ⟨1,by omega,y⟩
      exact ⟨2,by omega,by omega,by omega⟩
    obtain ⟨i,l,x,y⟩ := avoid
    exact ⟨i,by omega,by simp [build,l,change,x,y,same i l]⟩

theorem full {T : Table} {p : Nat → Nat} {tag : Nat → Word} {last m : Nat}
    (hm : 0 < m) (sel : Selection p last) (tags : Tags last m p tag)
    (old : Stage T 4 0 last) (lo : 2 ≤ last) :
    Complete (twist (build (norm T) p tag) (T 0)) (4+2*m) last := by
  have st := normalized_stage old
  have lock := (next_lock (initial T last) st lo (by omega)).2
  intro a b lt ub
  have wa := build_balanced hm sel tags st a (by omega)
  have wb := build_balanced hm sel tags st b ub
  apply twist_covers
  by_cases l : 2 ≤ a
  · exact leaf_edge sel tags lock l lt ub wa wb
  have anchor : a = 0 ∨ a = 1 := by omega
  have cov : Covers (norm T) 4 a b := by
    by_cases l' : 2 ≤ b
    · rcases anchor with e|e <;> subst a
      · exact (st.2 b l' ub).1
      · exact (st.2 b l' ub).2
    rw [show a = 0 by omega,show b = 1 by omega]
    exact st.1
  have keep : p a = 4 := by
    rcases anchor with e|e <;> subst a
    · exact sel.1
    · exact sel.2.1
  exact anchor_edge cov keep wa wb

/-- Existence of the tails, using Pascal rank to realize the desired weight.
    Sign and magnitude of the old bit need no coordination between leaves. -/
theorem allocate_per_row {last m : Nat} {p : Nat → Nat} (sel : Selection p last)
    (mid : Fits (fun i => Leaf last i ∧ p i = 4) (bin (2*m) m))
    (low : ∀ s, s<4 → Fits (fun i => Leaf last i ∧ p i = s) (bin (2*m) (m-1))) :
    ∃ tag, Tags last m p tag := by
  classical
  obtain ⟨a,ha,ia⟩ := mid
  have pick (s : Nat) : ∃ b : Nat → Nat, s<4 →
      (∀ i, Leaf last i ∧ p i = s → b i < bin (2*m) (m-1)) ∧
      ∀ i j, Leaf last i ∧ p i = s → Leaf last j ∧ p j = s → b i = b j → i = j := by
    by_cases h : s<4
    · obtain ⟨f,u,v⟩ := low s h
      exact ⟨f,fun _ => ⟨u,v⟩⟩
    exact ⟨fun _ => 0,fun l => (h l).elim⟩
  let b := fun s => Classical.choose (pick s)
  have bp (s : Nat) (h : s<4) := Classical.choose_spec (pick s) h
  let rank (i : Nat) := if p i < 4 then b (p i) i else a i
  let size (i : Nat) := if p i < 4 then m-1 else m
  have can (i : Nat) : ∃ f, i ≤ last →
      weight (2*m) f = size i ∧ (2 ≤ i → address (2*m) f = rank i) := by
    by_cases hi : i ≤ last
    · by_cases li : 2 ≤ i
      · have fit : rank i < bin (2*m) (size i) := by
          have up := sel.2.2 i hi
          by_cases e : p i < 4
          · simp [rank,size,e]; exact (bp (p i) e).1 i ⟨⟨li,hi⟩,rfl⟩
          · simp [rank,size,e]; exact ha i ⟨⟨li,hi⟩,by omega⟩
        obtain ⟨f,w,d⟩ := realize _ _ _ fit
        exact ⟨f,fun _ => ⟨w,fun _ => d⟩⟩
      · have h : p i = 4 := by
          rcases (show i = 0 ∨ i = 1 by omega) with e|e <;> subst i
          · exact sel.1
          · exact sel.2.1
        have eq : size i = m := by simp [size,h]
        obtain ⟨f,_,w⟩ := middle_exists (2*m) (fun _ => false)
        exact ⟨f,fun _ => ⟨by omega,fun l => (li l).elim⟩⟩
    exact ⟨fun _ => false,fun h => (hi h).elim⟩
  let tag := fun i => Classical.choose (can i)
  have aok (i : Nat) (h : i ≤ last) :
      weight (2*m) (tag i) = size i ∧ (2 ≤ i → address (2*m) (tag i) = rank i) :=
    Classical.choose_spec (can i) h
  refine ⟨tag,fun i h => (aok i h).1,?_⟩
  intro i j li lj same eq
  have hi := sel.2.2 i li.2
  have hj := sel.2.2 j lj.2
  have ranks := (Cube.unchanged (2*m) eq).2
  rw [(aok i li.2).2 li.1,(aok j lj.2).2 lj.1] at ranks
  by_cases l : p i < 4
  · have r : p j < 4 := by omega
    simp only [rank,if_pos l,if_pos r] at ranks
    rw [same] at ranks
    exact (bp (p j) r).2 _ _ ⟨li,same⟩ ⟨lj,rfl⟩ ranks
  · have r : ¬p j < 4 := by omega
    exact ia _ _ ⟨li,by omega⟩ ⟨lj,by omega⟩ (by simpa [rank,l,r] using ranks)

/-- Arbitrary size. Pick one old cell on each of the selected leaves,
    encoded by the row number 0..3, with 4 denoting no change. -/
theorem realize_per_row {T : Table} {last m : Nat} {p : Nat → Nat}
    (hm : 0 < m) (lo : 2 ≤ last) (old : Stage T 4 0 last) (sel : Selection p last)
    (mid : Fits (fun i => Leaf last i ∧ p i = 4) (bin (2*m) m))
    (low : ∀ s, s<4 → Fits (fun i => Leaf last i ∧ p i = s) (bin (2*m) (m-1))) :
    ∃ U, Complete U (4+2*m) last ∧
      ∀ i j, j < 4 → (T j i ≠ U j i ↔ j = p i) := by
  obtain ⟨tag,h⟩ := allocate_per_row sel mid low
  refine ⟨_,full hm sel h old lo,?_⟩
  intro i j l
  simp only [twist,build,if_pos l,change,norm]
  by_cases eq : j = p i <;> cases a : T j i <;> cases b : T 0 i <;>
    simp [eq]

/-- Arbitrary size. Pick one old cell on each of the selected leaves,
    encoded by the row number 0..3, with 4 denoting no change. -/
theorem realize_edits {T : Table} {last m : Nat} {p : Nat → Nat}
    (hm : 0 < m) (lo : 2 ≤ last) (old : Stage T 4 0 last) (sel : Selection p last)
    (mid : Fits (fun i => Leaf last i ∧ p i = 4) (bin (2*m) m))
    (low : Fits (fun i => Leaf last i ∧ p i < 4) (bin (2*m) (m-1))) :
    ∃ U, Complete U (4+2*m) last ∧
      ∀ i j, j < 4 → (T j i ≠ U j i ↔ j = p i) := by
  apply realize_per_row hm lo old sel mid
  intro s hs
  obtain ⟨f,v,w⟩ := low
  have keep (i) (h : Leaf last i ∧ p i = s) : Leaf last i ∧ p i < 4 := ⟨h.1,h.2 ▸ hs⟩
  exact ⟨f,fun i h => v i (keep i h),fun i j h g => w i j (keep i h) (keep j g)⟩

end Family
