import Std

/-!
The Price of Forgetting. All finite checks below use the kernel.
Headers, timing and a decoder's private storage are outside the message budget.
-/
namespace Handoff

/-- An arbitrary observation relation. The output can be the entire function
    from future event traces to required answers. -/
theorem exact_iff {X Y M N O : Type} (defaultOut : O)
    (ok : X → Y → Prop) (left : X → M) (right : Y → N) (f : X → Y → O) :
    (∃ d : M → N → O, ∀ x y, ok x y → d (left x) (right y) = f x y) ↔
    (∀ x y u v, ok x y → ok u v → left x = left u → right y = right v →
      f x y = f u v) := by
  constructor
  · rintro ⟨d,h⟩ x y u v hx hu hl hr
    rw [← h x y hx, ← h u v hu, hl, hr]
  · intro sep
    classical
    let cell (m : M) (n : N) (w : X × Y) :=
      ok w.1 w.2 ∧ left w.1 = m ∧ right w.2 = n
    refine ⟨fun m n => if h : ∃ w, cell m n w then
        f (Classical.choose h).1 (Classical.choose h).2 else defaultOut, ?_⟩
    intro x y h
    have ex : ∃ w, cell (left x) (right y) w := ⟨(x,y), h, rfl, rfl⟩
    dsimp only
    rw [dif_pos ex]
    have hh := Classical.choose_spec ex
    exact sep _ _ _ _ hh.1 h hh.2.1 hh.2.2

/-- Decoder columns name items. Row numbers are stable receipt symbols. -/
abbrev Table := Nat → Nat → Bool
def Covers (T : Table) (n a b : Nat) : Prop :=
  ∀ i j : Bool, ∃ r, r < n ∧ T r a = i ∧ T r b = j

def norm (T : Table) : Table := fun r a => T r a ^^ T 0 a

theorem norm_covers {T : Table} {n a b : Nat} (h : Covers T n a b) :
    Covers (norm T) n a b := by
  intro i j
  obtain ⟨r,hr,ha,hb⟩ := h (i ^^ T 0 a) (j ^^ T 0 b)
  refine ⟨r,hr,?_,?_⟩
  · unfold norm
    rw [ha]
    cases T 0 a <;> cases i <;> rfl
  · unfold norm
    rw [hb]
    cases T 0 b <;> cases j <;> rfl

local instance prodForall {α β : Type} (p : α × β → Prop)
    [h : Decidable (∀ a b, p (a,b))] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p (a,b)) ⟨fun f ⟨a,b⟩ => f a b, fun f a b => f (a,b)⟩

abbrev Triple := Bool × Bool × Bool
def tri (T : Table) (k a : Nat) : Triple := (T k a,T (k+1) a,T (k+2) a)
def above (x y : Triple) : Bool :=
  (x.1 && !y.1) || (x.2.1 && !y.2.1) || (x.2.2 && !y.2.2)
def apart (x y : Triple) : Bool := above x y && above y x

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- In the three-cube a triangle has a unique third vertex given its edge. -/
theorem rigid : ∀ a b x y : Triple, apart a b → apart a x → apart b x →
    apart a y → apart b y → x = y := by
  decide +kernel

theorem need_third : ∀ a b x : Triple, apart a b → apart a x → apart b x →
    a.2.2 ≠ b.2.2 ∨ a.2.2 ≠ x.2.2 := by
  decide +kernel

def Tied (T : Table) (k a b : Nat) := ∀ r, r < k → T r a = T r b
def Block (T : Table) (k start last : Nat) :=
  ∀ a b, start ≤ a → a ≤ last → start ≤ b → b ≤ last → Tied T k a b
def Stage (T : Table) (n a last : Nat) : Prop :=
  Covers T n a (a+1) ∧
  ∀ v, a+2 ≤ v → v ≤ last → Covers T n a v ∧ Covers T n (a+1) v

theorem rise {T : Table} {n k a b : Nat} (le : n ≤ k+3) (h : Tied T k a b)
    (e : ∃ r, r < n ∧ T r a = true ∧ T r b = false) :
    above (tri T k a) (tri T k b) := by
  obtain ⟨r,l,ha,hb⟩ := e
  have lo : k ≤ r := by
    apply Classical.byContradiction; intro bad
    have d := h r (by omega)
    simp [ha,hb] at d
  have choices : r = k ∨ r = k+1 ∨ r = k+2 := by omega
  rcases choices with e|e|e <;> subst r <;> simp [above,tri,ha,hb]

theorem separate {T : Table} {n k a b : Nat} (le : n ≤ k+3)
    (h : Tied T k a b) (c : Covers T n a b) : apart (tri T k a) (tri T k b) := by
  have flip : Tied T k b a := fun r l => (h r l).symm
  obtain ⟨r,l,ha,hb⟩ := c false true
  exact Bool.and_eq_true_iff.mpr ⟨rise le h (c true false),rise le flip ⟨r,l,hb,ha⟩⟩

theorem costs_three {T : Table} {n k a b c : Nat}
    (ab : Tied T k a b) (ac : Tied T k a c) (bc : Tied T k b c)
    (p : Covers T n a b) (q : Covers T n a c) (s : Covers T n b c) :
    k+3 ≤ n := by
  apply Classical.byContradiction; intro bad
  let U : Table := fun r x => if r < n then T r x else false
  have ht : ∀ x y, Tied T k x y → Tied U k x y := by
    intro x y h r hr
    simp [U,h r hr]
  have hc : ∀ x y, Covers T n x y → Covers U n x y := by
    intro x y h i j
    obtain ⟨r,l,u,v⟩ := h i j
    exact ⟨r,l,by simp [U,l,u],by simp [U,l,v]⟩
  have le : n ≤ k+3 := by omega
  have t := need_third _ _ _ (separate le (ht _ _ ab) (hc _ _ p))
    (separate le (ht _ _ ac) (hc _ _ q)) (separate le (ht _ _ bc) (hc _ _ s))
  have he : ¬ k+2 < n := by omega
  simp [tri,U,he] at t

theorem next_lock {T : Table} {n k a last : Nat}
    (h : Block T k a last) (st : Stage T n a last)
    (enough : a+2 ≤ last) (cap : n ≤ k+3) :
    n = k+3 ∧ Block T n (a+2) last := by
  have edge := separate cap (h a (a+1) (by omega) (by omega) (by omega) (by omega)) st.1
  have spokes : ∀ v, a+2 ≤ v → v ≤ last →
      apart (tri T k a) (tri T k v) ∧ apart (tri T k (a+1)) (tri T k v) := by
    intro v lv uv
    obtain ⟨x,y⟩ := st.2 v lv uv
    exact ⟨separate cap (h _ _ (by omega) (by omega) (by omega) uv) x,
           separate cap (h _ _ (by omega) (by omega) (by omega) uv) y⟩
  constructor
  · obtain ⟨x,y⟩ := st.2 (a+2) (by omega) enough
    have lo := costs_three (k:=k)
      (h a (a+1) (by omega) (by omega) (by omega) (by omega))
      (h a (a+2) (by omega) (by omega) (by omega) enough)
      (h (a+1) (a+2) (by omega) (by omega) (by omega) enough) st.1 x y
    omega
  · intro x y lx ux ly uy r hr
    have same := rigid _ _ _ _ edge (spokes x lx ux).1 (spokes x lx ux).2
      (spokes y ly uy).1 (spokes y ly uy).2
    have e : r < k ∨ r = k ∨ r = k+1 ∨ r = k+2 := by omega
    rcases e with e|e|e|e
    · exact h x y (by omega) ux (by omega) uy r e
    · subst r; exact congrArg Prod.fst same
    · subst r; exact congrArg (fun w : Triple => w.2.1) same
    · subst r; exact congrArg (fun w : Triple => w.2.2) same

theorem normalized_stage {T : Table} {n a last : Nat} (st : Stage T n a last) :
    Stage (norm T) n a last :=
  ⟨norm_covers st.1,fun v lo hi =>
    ⟨norm_covers (st.2 v lo hi).1,norm_covers (st.2 v lo hi).2⟩⟩

theorem initial (T : Table) (last : Nat) : Block (norm T) 1 0 last := by
  intro a b _ _ _ _ r l
  have : r = 0 := by omega
  subst r
  simp [norm]

/-- A single table models stable old decoder entries. At step i the first
    size (i+1) rows must cover the newly exposed edges. size 0 = 1 counts
    the normalization row. No optimality assumption beyond the stated cap. -/
theorem forced_growth (T : Table) (last : Nat) (size : Nat → Nat) (zero : size 0 = 1)
    (m : Nat) (enough : 2*m ≤ last)
    (steps : ∀ i, i < m → Stage T (size (i+1)) (2*i) last)
    (caps : ∀ i, i < m → size (i+1) ≤ size i + 3) :
    size m = 1 + 3*m ∧ Block (norm T) (size m) (2*m) last := by
  induction m with
  | zero => simp [zero,initial]
  | succ m ih =>
    have old := ih (by omega) (fun i l => steps i (by omega)) (fun i l => caps i (by omega))
    have nxt := next_lock old.2 (normalized_stage (steps m (by omega))) (by omega)
      (caps m (by omega))
    rw [Nat.mul_succ 2 m]
    exact ⟨by omega, nxt.2⟩

/-- A matching construction. Row zero is all false. Each subsequent block
    has three rows, with one zero per active column in its role position. -/
def greedy (r a : Nat) : Bool :=
  if r = 0 then false
  else decide ((r-1)%3 ≠ min 2 (a - 2*((r-1)/3)))

theorem greedy_block (i a : Nat) :
    tri greedy (1+3*i) a =
      if a = 2*i then (false,true,true)
      else if a = 2*i+1 then (true,false,true)
      else if 2*i+2 ≤ a then (true,true,false) else (false,true,true) := by
  simp only [tri,greedy]
  simp only [if_neg (show 1+3*i ≠ 0 by omega), if_neg (show 1+3*i+1 ≠ 0 by omega),
    if_neg (show 1+3*i+2 ≠ 0 by omega)]
  repeat' first | split | (simp <;> omega)

theorem greedy_covers (i a b : Nat) (ha : 2*i ≤ a) (ha' : a ≤ 2*i+1) (hab : a < b) :
    Covers greedy (1+3*(i+1)) a b := by
  have p := greedy_block i a
  have q := greedy_block i b
  have start : greedy 0 a = false ∧ greedy 0 b = false := by simp [greedy]
  intro u v
  have options : (a = 2*i ∧ b = 2*i+1) ∨ (a = 2*i ∧ 2*i+2 ≤ b) ∨
      (a = 2*i+1 ∧ 2*i+2 ≤ b) := by omega
  rcases options with ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩
  · rw [if_pos r] at p
    rw [if_neg (show b ≠ 2*i by omega),if_pos s] at q
    simp only [tri,Prod.mk.injEq] at p q
    cases u <;> cases v
    all_goals
      first
      | exact ⟨0,by omega,start⟩
      | exact ⟨1+3*i,by omega,p.1,q.1⟩
      | exact ⟨1+3*i+1,by omega,p.2.1,q.2.1⟩
      | exact ⟨1+3*i+2,by omega,p.2.2,q.2.2⟩
  all_goals
    rw [if_neg (show b ≠ 2*i by omega),if_neg (show b ≠ 2*i+1 by omega),if_pos s] at q
    first | rw [if_pos r] at p | rw [if_neg (show a ≠ 2*i by omega),if_pos r] at p
    try rw [if_neg (show a ≠ 2*i by omega)] at p
    simp only [tri,Prod.mk.injEq] at p q
  all_goals
    cases u <;> cases v
    all_goals
      first
      | exact ⟨0,by omega,start⟩
      | exact ⟨1+3*i,by omega,p.1,q.1⟩
      | exact ⟨1+3*i+1,by omega,p.2.1,q.2.1⟩
      | exact ⟨1+3*i+2,by omega,p.2.2,q.2.2⟩

theorem greedy_stage (i last : Nat) :
    Stage greedy (1+3*(i+1)) (2*i) last := by
  exact ⟨greedy_covers _ _ _ (by omega) (by omega) (by omega),
    fun v h _ => ⟨greedy_covers _ _ _ (by omega) (by omega) (by omega),
                   greedy_covers _ _ _ (by omega) (by omega) (by omega)⟩⟩

/-- Four-bit antichains have at most six elements. The chain decomposition
    below certifies the bound without relying on a combinatorics library. -/
abbrev Quad := Bool × Triple
def quad (T : Table) (k a : Nat) : Quad := (T k a,tri T (k+1) a)
def higher (x y : Quad) : Bool := (x.1 && !y.1) || above x.2 y.2

def chain : Quad → Nat
  | (false,false,false,false) | (true,false,false,false)
  | (true,true,false,false) | (true,true,true,false) | (true,true,true,true) => 0
  | (false,true,false,false) | (false,true,true,false) | (false,true,true,true) => 1
  | (false,false,true,false) | (true,false,true,false) | (true,false,true,true) => 2
  | (false,false,false,true) | (true,false,false,true) | (true,true,false,true) => 3
  | (false,true,false,true) => 4
  | (false,false,true,true) => 5

theorem six : ∀ x : Quad, chain x < 6 := by decide +kernel
theorem color : ∀ x y : Quad, higher x y → higher y x → chain x ≠ chain y := by
  decide +kernel

theorem pigeon (m : Nat) (f : Nat → Nat) (small : ∀ i, i ≤ m → f i < m)
    (inj : ∀ i j, i < j → j ≤ m → f i ≠ f j) : False := by
  induction m generalizing f with
  | zero => have := small 0 (by omega); omega
  | succ m ih =>
    let g (i : Nat) := if f i = m then f (m+1) else f i
    have lo (i) (hi : i ≤ m) := small i (by omega)
    have ne (i) (hi : i ≤ m) := inj i (m+1) (by omega) (by omega)
    have top := small (m+1) (by omega)
    apply ih g
    · intro i hi
      have := lo i hi
      have := ne i hi
      unfold g
      split <;> omega
    · intro i j lt le
      have := ne i (by omega)
      have := ne j le
      have := inj i j lt (by omega)
      unfold g
      split <;> split <;> omega

theorem rise4 {T : Table} {n k a b : Nat} (le : n ≤ k+4) (h : Tied T k a b)
    (e : ∃ r, r < n ∧ T r a = true ∧ T r b = false) :
    higher (quad T k a) (quad T k b) := by
  obtain ⟨r,l,ha,hb⟩ := e
  have lo : k ≤ r := by
    apply Classical.byContradiction; intro bad
    have d := h r (by omega)
    simp [ha,hb] at d
  have choices : r = k ∨ r = k+1 ∨ r = k+2 ∨ r = k+3 := by omega
  rcases choices with e|e|e|e <;> subst r <;> simp [higher,quad,above,tri,ha,hb]

def Complete (T : Table) (n last : Nat) : Prop :=
  ∀ a b, a < b → b ≤ last → Covers T n a b

theorem seven_need_five {T : Table} {k n base : Nat}
    (old : Block T k base (base+6)) (full : Complete T n (base+6)) :
    k+5 ≤ n := by
  apply Classical.byContradiction; intro bad
  have le : n ≤ k+4 := by omega
  apply pigeon 6 (fun i => chain (quad T k (base+i))) (fun _ _ => six _)
  intro i j hij hj
  have matchPair := full (base+i) (base+j) (by omega) (by omega)
  have tie := old (base+i) (base+j) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨r,l,ha,hb⟩ := matchPair false true
  exact color _ _ (rise4 le tie (matchPair true false))
    (rise4 le (show Tied T k (base+j) (base+i) from fun z hz => (tie z hz).symm)
      ⟨r,l,hb,ha⟩)

/-- Any optimal four-symbol first table at nine items forces at least nine
    symbols when every pair is subsequently admitted. -/
theorem locked_lower {T : Table} {n : Nat} (old : Stage T 4 0 8)
    (full : Complete T n 8) : 9 ≤ n := by
  have h := (next_lock (initial T 8) (normalized_stage old) (by omega) (by omega)).2
  exact seven_need_five (base:=2) h (fun a b l u => norm_covers (full a b l u))

theorem fresh_lower {T : Table} {n : Nat} (full : Complete T n 8) : 6 ≤ n :=
  seven_need_five (base:=0) (initial T 6)
    (fun a b l u => norm_covers (full a b l (by omega)))

/-- Dropping even a whole old pair (all four types on this one edge) cannot
    release a single decoder entry. Every ID has at least two old neighbors. -/
def KeepExcept (T U : Table) (p q : Nat) : Prop :=
  ∀ a b r, a < 2 → a < b → b ≤ 8 → r < 4 → (a ≠ p ∨ b ≠ q) →
      T r a = U r a ∧ T r b = U r b

theorem identical {T U : Table} {p q : Nat} (h : KeepExcept T U p q)
    (r i : Nat) (hr : r < 4) (hi : i ≤ 8) : T r i = U r i := by
  by_cases first : i < 2
  · by_cases y : q = 2
    · exact (h i 3 r first (by omega) (by omega) hr (by omega)).1
    · exact (h i 2 r first (by omega) (by omega) hr (by omega)).1
  · by_cases x : p = 0
    · exact (h 1 i r (by omega) (by omega) hi hr (by omega)).2
    · exact (h 0 i r (by omega) (by omega) hi hr (by omega)).2

theorem cannot_drop_one {T U : Table} {n p q : Nat} (old : Stage T 4 0 8)
    (keep : KeepExcept T U p q) (full : Complete U n 8) : 9 ≤ n := by
  have transfer (a b : Nat) (l : a < b) (u : b ≤ 8) (h : Covers T 4 a b) :
      Covers U 4 a b := by
    intro x y
    obtain ⟨r,hr,hx,hy⟩ := h x y
    exact ⟨r,hr,(identical keep r a hr (by omega)).symm.trans hx,
      (identical keep r b hr u).symm.trans hy⟩
  apply locked_lower _ full
  exact ⟨transfer 0 1 (by omega) (by omega) old.1, fun b lb ub =>
    ⟨transfer _ _ (by omega) ub (old.2 b lb ub).1,
     transfer _ _ (by omega) ub (old.2 b lb ub).2⟩⟩

/-- Every row of an optimal four-symbol code is used on each covered edge. -/
theorem hits_all (f : Bool → Bool → Fin 4)
    (inj : ∀ a b c d, f a b = f c d → a = c ∧ b = d)
    (r : Fin 4) : ∃ a b, f a b = r := by
  let v := f false false
  let w := f false true
  let x := f true false
  let y := f true true
  have h1 : v ≠ w := fun h => Bool.false_ne_true (inj _ _ _ _ h).2
  have h2 : v ≠ x := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have h3 : v ≠ y := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have h4 : w ≠ x := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have h5 : w ≠ y := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have h6 : x ≠ y := fun h => Bool.false_ne_true (inj _ _ _ _ h).2
  have perm : ∀ v w x y r : Fin 4, v ≠ w → v ≠ x → v ≠ y → w ≠ x → w ≠ y → x ≠ y →
      v = r ∨ w = r ∨ x = r ∨ y = r := by decide +kernel
  rcases perm v w x y r h1 h2 h3 h4 h5 h6 with e|e|e|e
  · exact ⟨false,false,e⟩
  · exact ⟨false,true,e⟩
  · exact ⟨true,false,e⟩
  · exact ⟨true,true,e⟩

def mask (l : List Nat) : Table := fun r a => (l[r]?.getD 0).testBit a
def Check (T : Table) (n : Nat) :=
  ∀ a b : Fin 9, a.val < b.val → ∀ u v : Bool, ∃ r : Fin n,
    T r a = u ∧ T r b = v

theorem sound {T : Table} {n : Nat} (h : Check T n) : Complete T n 8 := by
  intro a b l u x y
  obtain ⟨r,p,q⟩ := h ⟨a,by omega⟩ ⟨b,by omega⟩ l x y
  exact ⟨r.val,r.isLt,p,q⟩
def fresh : Table := mask [511, 15, 113, 402, 164, 328]
theorem fresh_ok : Complete fresh 6 8 := by
  apply sound
  unfold Check
  decide +kernel

def locked : Table := mask [0, 510, 509, 3, 60, 452, 72, 144, 288]
theorem locked_ok : Complete locked 9 8 := by
  apply sound
  unfold Check
  decide +kernel

def patched : Table := mask [256, 510, 509, 3, 28, 100, 168, 208]
theorem patched_ok : Complete patched 8 8 := by
  apply sound
  unfold Check
  decide +kernel


theorem locked_first : Stage locked 4 0 8 := by
  have all : ∀ a b : Fin 9, a.val < 2 → a.val < b.val → ∀ u v : Bool,
      ∃ r : Fin 4, locked r a = u ∧ locked r b = v := by decide +kernel
  have edge (a b : Nat) (ha : a < 2) (hb : b ≤ 8) (h : a < b) : Covers locked 4 a b := by
    intro x y
    obtain ⟨r,p,q⟩ := all ⟨a,by omega⟩ ⟨b,by omega⟩ ha h x y
    exact ⟨r.val,r.isLt,p,q⟩
  exact ⟨edge 0 1 (by omega) (by omega) (by omega),
    fun v l u => ⟨edge _ _ (by omega) u (by omega), edge _ _ (by omega) u (by omega)⟩⟩

theorem initial_lower {T : Table} {n : Nat} (st : Stage T n 0 8) : 4 ≤ n := by
  by_cases cap : n ≤ 4
  · have h := (next_lock (initial T 8) (normalized_stage st) (by omega) cap).1
    omega
  · omega

/-- Each old pair uses rows 0..3 once each. Exactly the two row-0 types
    (0,8,0,0) and (1,8,0,0) now need row 4. -/
theorem exact_patch :
    ∀ a b : Fin 9, a.val < 2 → a.val < b.val → ∀ r : Fin 4,
    ((locked r a ≠ patched r a ∨ locked r b ≠ patched r b) ↔
      (b.val = 8 ∧ r.val = 0)) ∧
    (b.val = 8 → r.val = 0 → locked r a = false ∧ locked r b = false ∧
      patched 4 a = false ∧ patched 4 b = false) := by decide +kernel

def Valid (T : Table) (E : Nat → Nat → Bool → Bool → Fin 4) :=
  ∀ a b, a < 2 → a < b → b ≤ 8 → ∀ x y,
    T (E a b x y) a = x ∧ T (E a b x y) b = y

/-- This starts from the encoder contract. At most one exceptional pair
    of items is allowed, even if all its status assignments are reissued. -/
theorem one_pair_insufficient {T U : Table} {E : Nat → Nat → Bool → Bool → Fin 4}
    {p q n : Nat} (ok : Valid T E) (full : Complete U n 8)
    (kept : ∀ a b, a < 2 → a < b → b ≤ 8 → (a ≠ p ∨ b ≠ q) → ∀ x y,
      U (E a b x y) a = x ∧ U (E a b x y) b = y) : 9 ≤ n := by
  have edge (a b : Nat) (ha : a < 2) (l : a < b) (hb : b ≤ 8) : Covers T 4 a b :=
    fun x y => ⟨(E a b x y).val, (E a b x y).isLt, ok a b ha l hb x y⟩
  have old : Stage T 4 0 8 := ⟨edge 0 1 (by omega) (by omega) (by omega),
    fun v l u => ⟨edge _ _ (by omega) (by omega) u,edge _ _ (by omega) (by omega) u⟩⟩
  apply cannot_drop_one (p:=p) (q:=q) old _ full
  intro a b r ha l hb hr ex
  have get := ok a b ha l hb
  have inj : ∀ x y u v, E a b x y = E a b u v → x = u ∧ y = v := by
    intro x y u v same
    have both := get x y
    rw [same] at both
    exact ⟨both.1.symm.trans (get u v).1,both.2.symm.trans (get u v).2⟩
  obtain ⟨x,y,eq⟩ := hits_all (E a b) inj ⟨r,hr⟩
  have orig := get x y
  have new := kept a b ha l hb ex x y
  rw [eq] at orig new
  exact ⟨orig.1.trans new.1.symm,orig.2.trans new.2.symm⟩

/-- Two currently valid, independent withdrawals expose a latent bit.
    The visible status before then is identical for both bits. -/
inductive Event where | dropA | dropB | stale | other
  deriving DecidableEq

def answer (reserve : Bool) (xs : List Event) : Bool :=
  if Event.dropA ∈ xs ∧ Event.dropB ∈ xs then reserve else true

theorem two_needed (xs : List Event) (l : xs.length < 2) :
    answer true xs = answer false xs := by
  cases xs with
  | nil => simp [answer]
  | cons a rest =>
    cases rest with
    | nil => cases a <;> simp [answer]
    | cons => simp at l; omega

theorem exposed (u v : Bool) :
    answer u [.dropA,.dropB] = answer v [.dropA,.dropB] ↔ u = v := by
  simp [answer]

/-- Correctness at every prefix through two events on both possible
    selections is equivalent to the static edge condition. -/
theorem trace_iff (T : Table) (n a b : Nat) :
    (∀ x y, ∃ r, r < n ∧ ∀ xs : List Event, xs.length ≤ 2 →
      answer (T r a) xs = answer x xs ∧ answer (T r b) xs = answer y xs) ↔
    Covers T n a b := by
  constructor
  · intro h x y
    obtain ⟨r,l,p⟩ := h x y
    have q := p [.dropA,.dropB] (by decide)
    exact ⟨r,l,(exposed _ _).mp q.1,(exposed _ _).mp q.2⟩
  · intro h x y
    obtain ⟨r,l,p,q⟩ := h x y
    exact ⟨r,l,fun _ _ => by rw [p,q]; exact ⟨rfl,rfl⟩⟩

end Handoff

namespace Handoff

/-- Three more rows always suffice, even if previous choices were different.
    Row zero supplies one pair. The complementary-role construction supplies
    the other three after toggling each column by its old first bit. -/
def extend (T : Table) (k a : Nat) : Table := fun r v =>
  if r < k then T r v
  else (greedy (1 + (r - k)) (v - a)) ^^ T 0 v

theorem append_three (T : Table) (k a last : Nat) (hk : 0 < k) :
    (∀ r v, r < k → extend T k a r v = T r v) ∧
      Stage (extend T k a) (k+3) a last := by
  constructor
  · intro r v h
    simp [extend,h]
  · have edge (i j : Nat) (l : a ≤ i) (u : i ≤ a+1) (s : i < j) :
        Covers (extend T k a) (k+3) i j := by
      intro x y
      obtain ⟨r,l',p,q⟩ := greedy_covers 0 (i-a) (j-a)
        (by omega) (by omega) (by omega) (x ^^ T 0 i) (y ^^ T 0 j)
      have flip (z w : Bool) : ((z ^^ w) ^^ w) = z := by cases z <;> cases w <;> rfl
      by_cases hr : r = 0
      · subst r
        refine ⟨0,by omega,?_,?_⟩
        · simp only [extend,if_pos hk]
          calc
            _ = (greedy 0 (i-a) ^^ T 0 i) := by simp [greedy]
            _ = _ := by rw [p,flip]
        · simp only [extend,if_pos hk]
          calc
            _ = (greedy 0 (j-a) ^^ T 0 j) := by simp [greedy]
            _ = _ := by rw [q,flip]
      · have ge : ¬ k+r-1 < k := by omega
        have eq : 1+(k+r-1-k) = r := by omega
        exact ⟨k+r-1,by omega,by simp only [extend,if_neg ge,eq,p,flip],
          by simp only [extend,if_neg ge,eq,q,flip]⟩
    exact ⟨edge _ _ (by omega) (by omega) (by omega),
      fun v l _ => ⟨edge _ _ (by omega) (by omega) (by omega),
        edge _ _ (by omega) (by omega) (by omega)⟩⟩

end Handoff
