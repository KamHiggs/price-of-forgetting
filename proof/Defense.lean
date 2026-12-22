import Readings

/-!
Graph extensions to The Price of Forgetting.
Edges are specified at i < j ≤ last. Color names range from 0 to b-1.
The theorems use fixed job IDs and literal row numbers.
-/
namespace Defense
open Handoff Family Cube Classical
noncomputable section
abbrev Graph := Nat → Nat → Prop
variable {T U : Table} {E : Graph} {q r last m : Nat}

def Meets (E : Graph) (last n : Nat) (U : Table) :=
  ∀ i j, i < j → j ≤ last → E i j → Covers U n i j

def Colors (E : Graph) (last b : Nat) :=
  ∃ f : Nat → Nat, (∀ i, i ≤ last → f i < b) ∧
    ∀ i j, i < j → j ≤ last → E i j → f i ≠ f j

def Same (T U : Table) (q i : Nat) := ∀ s, s < q → T s i = U s i
def conflict (E : Graph) (T : Table) (q : Nat) : Graph :=
  fun i j => E i j ∧ Tied (norm T) q i j

/-- A covered pair with matching old columns (after independent complements)
    must use incomparable tails. One chain color works for every edge. -/
theorem forceColor {i j : Nat} (a : Same T U q i) (b : Same T U q j)
    (h : Tied (norm T) q i j) (both : Covers U (q+r) i j) :
    color r (tail (twist U (T 0)) q i) ≠ color r (tail (twist U (T 0)) q j) := by
  have tie : Tied (twist U (T 0)) q i j := by
    intro s l
    unfold twist
    rw [← a s l,← b s l]
    exact h s l
  have c := twist_covers (T 0) both
  obtain ⟨s,l,x,y⟩ := c false true
  exact Cube.distinct (after_lock tie (c true false))
    (after_lock (fun s l => (tie s l).symm) ⟨s,l,y,x⟩)

/-- Sufficient structural hypothesis. Each required pair already covers all
    four outcomes, or has a shared nonconstant prefix after normalization. -/
def Shape (E : Graph) (T : Table) (last q : Nat) :=
  ∀ i j, i < j → j ≤ last → E i j →
    Covers (norm T) q i j ∨
    (Tied (norm T) q i j ∧ ∀ b : Bool, ∃ s, s < q ∧ norm T s i = b)

/-- Zero changes, on arbitrary target graphs. No evenness required. -/
theorem preserve_iff (shape : Shape E T last q) :
    (∃ U, Meets E last (q+r) U ∧ ∀ i, i ≤ last → Same T U q i) ↔
    Colors (conflict E T q) last (bin r (r/2)) := by
  constructor
  · rintro ⟨U,ok,keep⟩
    refine ⟨fun i => color r (tail (twist U (T 0)) q i),fun _ _ => color_lt ..,?_⟩
    intro i j l u h
    exact forceColor (keep i (by omega)) (keep j u) h.2 (ok i j l u h.1)
  rintro ⟨f,bound,sep⟩
  have get (i : Nat) : ∃ g : Word, i ≤ last →
      weight r g = r/2 ∧ address r g = f i := by
    by_cases l : i ≤ last
    · obtain ⟨g,h⟩ := realize _ _ _ (bound i l)
      exact ⟨g,fun _ => h⟩
    exact ⟨fun _ => false,fun x => (l x).elim⟩
  let g := fun i => choose (get i)
  have eq (i) (l : i≤last) : weight r (g i) = r/2 ∧ address r (g i) = f i :=
    choose_spec (get i) l
  let W : Table := fun s i => if s<q then norm T s i else g i (s-q)
  refine ⟨twist W (T 0),?_,?_⟩
  · intro i j l u edge
    apply twist_covers
    rcases shape i j l u edge with old|⟨tie,diag⟩
    · intro x y
      obtain ⟨s,h,a,b⟩ := old x y
      exact ⟨s,by omega,by simp [W,h,a],by simp [W,h,b]⟩
    have di (x : Bool) : ∃ s, s<q+r ∧ W s i = x ∧ W s j = x := by
      obtain ⟨s,h,a⟩ := diag x
      exact ⟨s,by omega,by simp [W,h,a],by simp [W,h,← tie s h,a]⟩
    have ne : ¬∀ s, s<r → g i s = g j s := by
      intro same
      exact sep i j l u ⟨edge,tie⟩
        (((eq i (by omega)).2.symm.trans (unchanged r same).2).trans (eq j u).2)
    have wt := (eq i (by omega)).1.trans (eq j u).1.symm
    intro x y
    cases x <;> cases y
    · exact di false
    · obtain ⟨s,h,b,a⟩ := equal_cut wt.symm (fun h => ne (fun s l => (h s l).symm))
      exact ⟨q+s,by omega,by simp [W,a,show ¬ q+s<q by omega],by simp [W,b,show ¬ q+s<q by omega]⟩
    · obtain ⟨s,h,a,b⟩ := equal_cut wt ne
      exact ⟨q+s,by omega,by simp [W,a,show ¬ q+s<q by omega],by simp [W,b,show ¬ q+s<q by omega]⟩
    · exact di true
  · intro i _ s l
    simp [twist,W,l,norm]

/-- If every job was part of some covered old pair, four rows force
    balance. This covers any original graph without isolated vertices. -/
theorem shape_four (E : Graph)
    (used : ∀ i, i ≤ last → ∃ j, Covers T 4 i j ∨ Covers T 4 j i) :
    Shape E T last 4 := by
  have wt (i) (l : i ≤ last) : weight 4 (col (norm T) i) = 2 := by
    obtain ⟨j,h|h⟩ := used i l
    · exact (old_balanced (norm_covers h)).1
    · exact (old_balanced (norm_covers h)).2
  intro i j l u _
  have a := wt i (by omega)
  have b := wt j u
  by_cases e : Tied (norm T) 4 i j
  · refine Or.inr ⟨e,?_⟩
    obtain ⟨k,h|h⟩ := used i (by omega)
    · intro x
      obtain ⟨s,v,w,_⟩ := norm_covers h x false
      exact ⟨s,v,w⟩
    · intro x
      obtain ⟨s,v,_,w⟩ := norm_covers h false x
      exact ⟨s,v,w⟩
  exact Or.inl (balanced (by rw [a]) (by rw [b]) e ⟨0,by decide,by simp [norm]⟩)


/-- E specifies the extra leaf pairs. Keep both anchors connected to every job. -/
def grow (E : Graph) : Graph := fun i j => i < 2 ∨ E i j
def rest (E : Graph) (P : Nat → Prop) : Graph :=
  fun i j => 2 ≤ i ∧ E i j ∧ ¬P i ∧ ¬P j

theorem forced (lo : 2 ≤ last) (old : Stage T 4 0 last)
    (new : Meets (grow E) last (4+2*m) U) :
    Colors (rest E (touched T U last)) last (bin (2*m) m) := by
  have lock := (next_lock (initial T last) (normalized_stage old) lo (by omega)).2
  refine ⟨fun i => color (2*m) (tail (twist U (T 0)) 4 i),fun i _ => Prism.mid_lt m _,?_⟩
  rintro i j l u ⟨li,edge,pi,pj⟩
  apply forceColor _ _ (lock i j li (by omega) (by omega) u) (new i j l u (Or.inr edge))
  · intro s h
    exact byContradiction fun ne => pi ⟨⟨li,by omega⟩,s,h,ne⟩
  · intro s h
    exact byContradiction fun ne => pj ⟨⟨by omega,u⟩,s,h,ne⟩

def selected (E : Graph) (P : Nat → Prop) : Graph :=
  fun i j => 2 ≤ i ∧ E i j ∧ P i ∧ P j

/-- Reuse a palette made from a complete auxiliary book. The edited leaves
    may share slots provided that no required edge gets the same slot twice. -/
theorem suffice (hm : 0<m) (lo : 2≤last) (old : Stage T 4 0 last)
    (P : Nat → Prop) (leaves : ∀ i, P i → Leaf last i)
    (keep : Colors (rest E P) last (bin (2*m) m))
    (edit : Colors (selected E P) last (4*bin (2*m) (m-1))) :
    ∃ U, Meets (grow E) last (4+2*m) U ∧
      totalFee T U (last+1) = 2*tally P (last+1) ∧
      Readings.cells T U (last+1) = tally P (last+1) := by
  obtain ⟨f,bf,sf⟩ := keep
  obtain ⟨g,bg,sg⟩ := edit
  let d := 4*bin (2*m) (m-1)
  let b := bin (2*m) m
  let top := 1+d+b
  let S : Table := fun s i => norm T s (min i 2)
  have st := normalized_stage old
  have base : Stage S 4 0 top := by
    refine ⟨st.1,?_⟩
    intro i l _
    have h := st.2 2 (by decide) lo
    simpa only [S,Covers,show min i 2 = 2 by omega,show min 0 2 = 0 by decide,
      show min (0+1) 2 = 1 by decide] using h
  have hb : 0<b := Nat.zero_lt_of_lt (bf 0 (by omega))
  have hi : 2≤top := by unfold top; omega
  let p := spread d (bin (2*m) (m-1))
  have sp := spread_info (d:=d) (w:=bin (2*m) (m-1)) (last:=top) (by unfold d; omega)
  have mid : Fits (fun i => Leaf top i ∧ p i = 4) b := by
    have first (i) (h : Leaf top i ∧ p i = 4) : 2+d≤i ∧ i≤1+d+b := by
      unfold Leaf top p spread at h
      split at h
      · omega
      repeat' first | omega | split at h
    exact ⟨fun i => i-(2+d),fun i h => by have := first i h; dsimp; omega,
      fun i j a c e => by have := first i a; have := first j c; dsimp at e; omega⟩
  obtain ⟨V,complete,plan⟩ := realize_per_row hm hi base sp.1 mid
    (fun s h => slots_of_count (fun _ x => Nat.lt_succ_of_le x.1.2) (sp.2 s h))
  let a := fun i => if i<2 then i else if P i then 2+g i else 2+d+f i
  have bound (i) (u : i≤last) : a i ≤ top := by
    have h : g i < d := bg i u
    have z : f i < b := bf i u
    unfold a top
    repeat' first | omega | split
  have separate (i j) (l : i<j) (u : j≤last) (e : grow E i j) : a i ≠ a j := by
    by_cases h : i<2
    · simp only [a,if_pos h]
      repeat' first | omega | split
    have l2 : 2≤i := by omega
    have ij := Or.resolve_left e h
    have x : g i<d := bg i (by omega)
    have y : g j<d := bg j u
    simp only [a,if_neg h,if_neg (show ¬j<2 by omega)]
    split <;> rename_i pi <;> split <;> rename_i pj
    · have := sg i j l u ⟨l2,ij,pi,pj⟩; omega
    · omega
    · omega
    · have := sf i j l u ⟨l2,ij,pi,pj⟩; omega
  let U := twist (fun s i => V s (a i)) (T 0)
  have ok : Meets (grow E) last (4+2*m) U := by
    intro i j l u e
    apply twist_covers
    rcases Nat.lt_or_gt_of_ne (separate i j l u e) with x|x
    · exact complete _ _ x (bound j u)
    intro v w
    obtain ⟨s,hs,hj,hi⟩ := complete _ _ x (bound i (by omega)) w v
    exact ⟨s,hs,hi,hj⟩
  have lock := (next_lock (initial T last) st lo (by omega)).2
  have same (i s) (v : i≤last) (l : s<4) : S s (a i) = norm T s i := by
    by_cases h : i<2
    · simp [S,a,h,show min i 2 = i by omega]
    have aux : min (a i) 2 = 2 := by
      unfold a
      rw [if_neg h]
      split <;> omega
    unfold S
    rw [aux]
    exact lock 2 i (by decide) lo (by omega) v s l
  let pos := fun i => if i≤last then p (a i) else 4
  have sel : Selection pos last := by
    refine ⟨by simp [pos,a,p,spread],by simp [pos,a,p,spread,show 1≤last by omega],?_⟩
    intro i h
    simp only [pos,if_pos h]
    exact sp.1.2.2 _ (bound i h)
  -- Fill all unused columns with the original table. ExactEdits also
  -- quantifies over indices beyond the finite graph.
  let W : Table := fun s i => if i≤last then U s i else T s i
  have exacts : ExactEdits T W pos := by
    intro i s h
    by_cases l : i≤last
    · have aux := plan (a i) s h
      rw [same i s l h] at aux
      simp only [W,U,twist,pos,if_pos l]
      change T s i ≠ (V s (a i) ^^ T 0 i) ↔ s = p (a i)
      rw [← aux]
      unfold norm
      cases T s i <;> cases V s (a i) <;> cases T 0 i <;> decide
    · simp [W,pos,l,show s≠4 by omega]
  have chosenP : chosen pos last = P := by
    funext i
    apply propext
    by_cases leaf : Leaf last i
    · have l := leaf.2
      have h : g i<d := bg i l
      simp only [chosen,pos,if_pos l,a,if_neg (show ¬i<2 from Nat.not_lt.mpr leaf.1)]
      by_cases yes : P i
      · rw [if_pos yes]
        simp only [p,spread,if_neg (show ¬(2+g i<2 ∨ d+2≤2+g i) by omega)]
        repeat' first | split | simp [yes] | exact leaf
      · simp [yes,p,spread,show d+2≤2+d+f i by omega]
    · simp [chosen,leaf,show ¬P i from fun h => leaf (leaves i h)]
  have charge := exact_fee sel exacts (last+1) (by omega)
  rw [chosenP] at charge
  have sameA (i) (hi : i<2) (s) (l : s<4) : T s i = W s i := by
    have k : pos i = 4 := by
      rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i
      · exact sel.1
      · exact sel.2.1
    exact byContradiction fun ne => (show s≠4 by omega) (((exacts _ _ l).mp ne).trans k)
  have count := Readings.two_per_cell T W (last+1) sameA
  refine ⟨W,?_,charge,by omega⟩
  intro i j l u e v w
  obtain ⟨s,h,x,y⟩ := ok i j l u e v w
  exact ⟨s,h,by simp [W,show i≤last by omega,x],by simp [W,u,y]⟩


theorem positive_bin {u v : Nat} (h : v ≤ u) : 0 < bin u v := by
  induction u generalizing v with
  | zero => simp [bin,show v=0 by omega]
  | succ u ih =>
    cases v with
    | zero => simp [bin]
    | succ v =>
      have := ih (v:=v) (by omega)
      rw [bin]
      omega

theorem cell_count (T U : Table) (last n : Nat) :
    tally (touched T U last) n ≤ Readings.cells T U n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tally,Readings.cells]
    by_cases h : touched T U last n
    · rw [if_pos h]
      obtain ⟨_,r,l,d⟩ := h
      have := tally_lt (fun s => T s n ≠ U s n) r 4 l d
      omega
    · rw [if_neg h]
      omega

/-- Exact decision reduction for low budgets. Edits are allowed anywhere.
    P is a set of ORDINARY JOBS, not edges or columns of the new codebook
    to discard. Removing P is only a test on the conflict graph. -/
theorem budget_iff {t : Nat} {fee keys : Nat} (cost : t = min (fee/2) keys) (hm : 0<m) (lo : 2≤last)
    (old : Stage T 4 0 last) (small : t ≤ 4*bin (2*m) (m-1)) :
    (∃ U, Meets (grow E) last (4+2*m) U ∧
      totalFee T U (last+1) ≤ fee ∧ Readings.cells T U (last+1) ≤ keys) ↔
    (∃ P, (∀ i, P i → Leaf last i) ∧ tally P (last+1) ≤ t ∧
      Colors (rest E P) last (bin (2*m) m)) := by
  constructor
  · rintro ⟨U,new,h⟩
    have := fee_lower (T:=T) (U:=U) (last:=last) (last+1)
    have := cell_count T U last (last+1)
    exact ⟨touched T U last,fun _ x => x.1,by omega,forced lo old new⟩
  rintro ⟨P,leaves,num,keep⟩
  have fit : Fits P (4*bin (2*m) (m-1)) :=
    slots_of_count (fun i h => Nat.lt_succ_of_le (leaves i h).2) (Nat.le_trans num small)
  obtain ⟨f,bound,inj⟩ := fit
  have edit : Colors (selected E P) last (4*bin (2*m) (m-1)) := by
    refine ⟨fun i => if P i then f i else 0,?_,?_⟩
    · intro i _
      have := positive_bin (u:=2*m) (v:=m-1) (by omega)
      dsimp only
      split
      · exact bound i (by assumption)
      · omega
    rintro i j l u ⟨_,_,a,b⟩
    dsimp only
    rw [if_pos a,if_pos b]
    exact fun e => (Nat.ne_of_lt l) (inj i j a b e)
  obtain ⟨U,h,f1,f2⟩ := suffice hm lo old P leaves keep edit
  exact ⟨U,h,by omega,by omega⟩


/-- One missing leaf pair at the first bend. This is for EVERY old book
    on nine jobs. It doesn't depend on a convenient original table. -/
theorem one_missing (old : Stage T 4 0 8) :
    (∃ U, Meets (fun i j => ¬(i=2 ∧ j=8)) 8 8 U ∧
      totalFee T U 9 = 0 ∧ Readings.cells T U 9 = 0) ∧
    (∃ U, Complete U 8 8 ∧ totalFee T U 9 = 2) ∧
    (∀ V, Complete V 8 8 → 2 ≤ totalFee T V 9) := by
  let H : Graph := fun i j => ¬(i=2 ∧ j=8)
  have zero : ∃ U, Meets (grow H) 8 8 U ∧ totalFee T U 9 ≤ 0 ∧ Readings.cells T U 9 ≤ 0 := by
    apply (budget_iff (m:=2) (t:=0) (fee:=0) (keys:=0)
      (by decide) (by decide) (by decide) old (by decide)).mpr
    refine ⟨fun _ => False,fun _ h => h.elim,?_,?_⟩
    · rw [Readings.zero_count _ _ (fun _ _ h => h)]
      exact Nat.le_refl _
    · refine ⟨fun i => if i=8 then 0 else i-2,?_,?_⟩
      · intro i l
        dsimp only
        rw [show bin (2*2) 2 = 6 by decide +kernel]
        split <;> omega
      rintro i j l u ⟨lo,e,_⟩
      unfold H at e
      dsimp only
      repeat' first | omega | split
  obtain ⟨U,h,a,b⟩ := zero
  refine ⟨⟨U,fun i j l u e => h i j l u (Or.inr e),by omega,by omega⟩,?_⟩
  have opt := Upgrade.minimum_recall (m:=2) (by decide) (by decide) old (by decide +kernel)
  rw [show Upgrade.price (8-1) 2 = 2 by decide +kernel] at opt
  exact opt

/-- At six codes the tempting unrestricted extrapolation fails. One must
    set aside five of seven mutually adjacent leaves to leave a bipartite
    graph. Four one-edit slots are available. Ten affected types won't do. -/
theorem beyond (old : Stage T 4 0 8) :
    (∃ U, Complete U 6 8 ∧ totalFee T U 9 = 12) ∧
    (∀ V, Complete V 6 8 → 12 ≤ totalFee T V 9) := by
  have opt := Upgrade.minimum_recall (m:=1) (by decide) (by decide) old (by decide +kernel)
  rw [show Upgrade.price (8-1) 1 = 12 by decide +kernel] at opt
  exact opt

end
end Defense
