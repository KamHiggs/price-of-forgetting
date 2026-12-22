import Std

/-!
A self-contained finite width argument. Partition a Boolean cube into
symmetric chains by attaching the new top to the old zero half. Encode each
chain by the index of its middle element in Pascal order.
-/
namespace Cube
abbrev Word := Nat → Bool
def weight : Nat → Word → Nat
  | 0, _ => 0
  | n+1, f => weight n f + (f n).toNat

def bin : Nat → Nat → Nat
  | 0, w => if w=0 then 1 else 0
  | _+1, 0 => 1
  | n+1, w+1 => bin n (w+1) + bin n w

def address : Nat → Word → Nat
  | 0, _ => 0
  | n+1, f => if f n then bin n (weight n f + 1) + address n f else address n f

theorem rank_lt (n : Nat) (f : Word) : address n f < bin n (weight n f) := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    cases h : f n
    · simp [weight,address,h]
      cases p : weight n f with
      | zero =>
        have one : bin n 0 = 1 := by cases n <;> rfl
        rw [p,one] at ih
        exact ih
      | succ w =>
        rw [p] at ih
        rw [bin]
        omega
    · simp [weight,address,h,bin,ih]

theorem rank_inj {n : Nat} {f g : Word} (w : weight n f = weight n g)
    (a : address n f = address n g) : ∀ i, i < n → f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have p := rank_lt n f
    have q := rank_lt n g
    have z : f n = g n := by
      cases x : f n <;> cases y : g n <;> try rfl
      · simp [address,weight,x,y] at w a
        rw [w] at p
        omega
      · simp [address,weight,x,y] at w a
        rw [← w] at q
        omega
    intro i l
    by_cases hi : i=n
    · subst i; exact z
    · simp [weight,z] at w
      cases t : g n <;> simp [address,z,t,w] at a
      all_goals exact ih w a i (by omega)

def setLast (f : Word) (n : Nat) (b : Bool) : Word :=
  fun i => if i=n then b else f i

theorem unchanged (n : Nat) {f g : Word} (e : ∀ i, i < n → f i = g i) :
    weight n f = weight n g ∧ address n f = address n g := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (fun i l => e i (by omega))
    simp [weight,address,p,q,e n (by omega)]

theorem realize (n w i : Nat) (hi : i < bin n w) :
    ∃ f : Word, weight n f = w ∧ address n f = i := by
  induction n generalizing w i with
  | zero =>
    simp [bin] at hi
    split at hi <;> try omega
    exact ⟨fun _ => false,by simp [weight]; omega,by simp [address]; omega⟩
  | succ n ih =>
    have add (w i : Nat) (hi : i < bin n w) (b : Bool) :
        ∃ f : Word, weight (n+1) f = w+b.toNat ∧
          address (n+1) f = (if b then bin n (w+1)+i else i) := by
      obtain ⟨f,fw,fa⟩ := ih w i hi
      have eq := unchanged n (f:=setLast f n b) (g:=f)
        (fun j l => by simp [setLast,show j ≠ n by omega])
      have last : setLast f n b n = b := by simp [setLast]
      exact ⟨setLast f n b,
        by simp [weight,last,eq.1,fw],by simp [address,last,eq.1,fw,eq.2,fa]⟩
    cases w with
    | zero =>
      have eq : bin n 0 = 1 := by cases n <;> rfl
      rw [bin] at hi
      exact add 0 i (by omega) false
    | succ w =>
      rw [bin] at hi
      by_cases small : i < bin n (w+1)
      · exact add (w+1) i small false
      · obtain ⟨f,a,b⟩ := add w (i-bin n (w+1)) (by omega) true
        exact ⟨f,a,by simp at b; omega⟩

/-- The key consists of the choices of inner (true) or outer (false)
    subchain. The lower endpoint is the number of inner choices. -/
def key : Nat → Word → List Bool
  | 0, _ => []
  | n+1, f =>
    let p := key n f
    (f n && decide (weight n f + p.count true < n)) :: p

theorem bounds (n : Nat) (f : Word) :
    (key n f).count true ≤ weight n f ∧ weight n f + (key n f).count true ≤ n := by
  induction n with
  | zero => simp [weight,key]
  | succ n ih =>
    cases e : f n <;> simp [weight,key,e,List.count_cons]
    all_goals first | omega | split <;> omega

theorem key_prefix (n : Nat) {f g : Word} (e : ∀ i, i < n → f i = g i) :
    key n f = key n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : ∀ i, i < n → f i = g i := fun i h => e i (by omega)
    simp [key,ih eq,(unchanged n eq).1,e n (by omega)]

theorem chain_order {n : Nat} {f g : Word} (e : key n f = key n g)
    (l : weight n f ≤ weight n g) : ∀ i, i<n → f i = true → g i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pf := (bounds n f).2
    have pg := (bounds n g).2
    simp only [key,List.cons.injEq] at e
    rw [e.2] at pf
    have both : weight n f ≤ weight n g ∧ (f n = true → g n = true) := by
      have eq := e.1
      rw [e.2] at eq
      cases x : f n <;> cases y : g n <;> simp [weight,x,y] at l eq ⊢ <;> omega
    intro i hi
    by_cases p : i=n
    · subst i; exact both.2
    exact ih e.2 both.1 i (by omega)

/-- Every rank between the two endpoints is attained on this chain. -/
theorem extend_rank (n : Nat) (f : Word) (w : Nat)
    (l : (key n f).count true ≤ w) (u : w + (key n f).count true ≤ n) :
    ∃ g, key n f = key n g ∧ weight n g = w := by
  induction n generalizing w with
  | zero => exact ⟨f,rfl,by simp [weight]; omega⟩
  | succ n ih =>
    let m := (key n f).count true
    let flag := f n && decide (weight n f + m < n)
    have z : key (n+1) f = flag :: key n f := rfl
    rw [z,List.count_cons] at l u
    have b := bounds n f
    have add (v : Nat) (lo : m ≤ v) (hi : v + m ≤ n) (c : Bool)
        (val : v+c.toNat = w) (lab : (c && decide (v+m<n)) = flag) :
        ∃ g, key (n+1) f = key (n+1) g ∧ weight (n+1) g = w := by
      obtain ⟨g,gk,gw⟩ := ih v lo hi
      let j := setLast g n c
      have same : ∀ i, i < n → j i = g i := fun i hi =>
        by simp [j,setLast,show i ≠ n by omega]
      have last : j n = c := by simp [j,setLast]
      have wg := (unchanged n same).1.trans gw
      refine ⟨j,?_,?_⟩
      · rw [z,key,last,key_prefix n same,← gk,wg]
        exact congrArg (fun bit => bit :: key n f) lab.symm
      · rw [weight,last,wg,val]
    cases ch : flag
    · simp [ch] at l u
      by_cases top : w+m ≤ n
      · exact add w l top false rfl ch.symm
      · have low : m ≤ weight n f := b.1
        have hi : weight n f + m ≤ n := b.2
        apply add (w-1) (by omega) (by omega) true
        · simp; omega
        · simp [ch]; omega
    · simp [ch] at l u
      change m + 1 ≤ w at l
      change w + (m + 1) ≤ n+1 at u
      apply add (w-1) (by omega) (by omega) true
      · simp; omega
      · simp [ch]; omega

theorem middle_exists (n : Nat) (f : Word) :
    ∃ g, key n f = key n g ∧ weight n g = n/2 := by
  have := bounds n f
  exact extend_rank n f (n/2) (by omega) (by omega)

noncomputable def middle (n : Nat) (f : Word) :=
  Classical.choose (middle_exists n f)
noncomputable def color (n : Nat) (f : Word) :=
  address n (middle n f)

theorem color_lt (n : Nat) (f : Word) : color n f < bin n (n/2) := by
  have h : weight n (middle n f) = n/2 := (Classical.choose_spec (middle_exists n f)).2
  exact h ▸ rank_lt n (middle n f)

theorem same_chain {n : Nat} {f g : Word} (e : color n f = color n g) :
    key n f = key n g := by
  have x : key n f = key n (middle n f) ∧ weight n (middle n f) = n/2 :=
    Classical.choose_spec (middle_exists n f)
  have y : key n g = key n (middle n g) ∧ weight n (middle n g) = n/2 :=
    Classical.choose_spec (middle_exists n g)
  rw [x.1,y.1]
  exact key_prefix n (rank_inj (x.2.trans y.2.symm) e)

theorem distinct {n : Nat} {f g : Word}
    (h : ∃ i, i<n ∧ f i = true ∧ g i = false)
    (t : ∃ j, j<n ∧ g j = true ∧ f j = false) : color n f ≠ color n g := by
  intro equal
  obtain ⟨i,l,p,q⟩ := h
  obtain ⟨j,u,x,y⟩ := t
  rcases Nat.le_total (weight n f) (weight n g) with a|a
  · have := chain_order (same_chain equal) a i l p
    simp [q] at this
  · have := chain_order (same_chain equal.symm) a j u x
    simp [y] at this

end Cube
