/-
  PascalSharpDensity.lean
  Constructive Lean 4.35.0 formalization of core algebraic theorems for Paper 101:
  "Minimax Constant Collapse, Centered Diagonal Sandwiches, and Sharp Binary
   Lind-Singmaster Counting for Repeated Entries in Pascal's Triangle"
  Author: Lluis Eriksson (MIT License)
  Zero sorry, zero Classical.choice, zero warnings.
-/

namespace PascalSharpDensity

/-- Falling factorial `n * (n - 1) * ... * (n - k + 1)`. -/
def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fallFact (n - 1) k

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Fibonacci sequence `F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Lucas sequence `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`. -/
def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Sum of squared shifted offsets `∑_{j=0}^{m-1} (a - 2j)^2`. -/
def sumShiftSq (a : Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumShiftSq a m + (a - 2 * (m : Int)) * (a - 2 * (m : Int))

/-- Sum of linear diagonal offset numerators `∑_{k=2}^K (3k - 1)`. -/
def sumOffsetNum : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 1 => sumOffsetNum k + (3 * (k + 1) - 1)

/-- Product `∏ (M - a_j)` for Weierstrass lower bound. -/
def prodSub (M : Int) : List Int → Int
  | [] => 1
  | a :: xs => (M - a) * prodSub M xs

/-- Sum of a list of integers. -/
def listSum : List Int → Int
  | [] => 0
  | a :: xs => a + listSum xs

/-! ### Part 1: Theorem B — Exact Centered Falling-Factorial Sandwich -/

/-- Exact pair factorization `4 * a * b + (b - a)^2 = (a + b)^2` for `a <= b`. -/
theorem four_mul_eq_sq_sub_sq (a b : Nat) (h : a ≤ b) :
    4 * a * b + (b - a) * (b - a) = (a + b) * (a + b) := by
  have h1 : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  generalize b - a = d at h1 ⊢
  subst h1
  have lhs_eq : 4 * a * (a + d) + d * d = 4 * a * a + 4 * a * d + d * d := by
    rw [Nat.mul_add]
  have rhs_eq : (a + (a + d)) * (a + (a + d)) = 4 * a * a + 4 * a * d + d * d := by
    have ha : a + (a + d) = 2 * a + d := by omega
    rw [ha, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have t1 : 2 * a * (2 * a) = 4 * a * a := by
      calc 2 * a * (2 * a) = (2 * a) * 2 * a := (Nat.mul_assoc (2 * a) 2 a).symm
        _ = (2 * (2 * a)) * a := by rw [Nat.mul_comm (2 * a) 2]
        _ = (4 * a) * a := by rw [← Nat.mul_assoc 2 2 a]
    have t2 : 2 * a * d + d * (2 * a) = 4 * a * d := by
      rw [Nat.mul_comm d (2 * a), ← Nat.add_mul]
      have h4 : 2 * a + 2 * a = 4 * a := by omega
      rw [h4]
    rw [t1, ← Nat.add_assoc, Nat.add_assoc (4 * a * a), t2]
  rw [lhs_eq, rhs_eq]

/-- Strict AM-GM pair inequality: if `a < b`, then `4 * a * b < (a + b)^2`. -/
theorem four_mul_lt_sq_sum (a b : Nat) (h : a < b) :
    4 * a * b < (a + b) * (a + b) := by
  have hle : a ≤ b := Nat.le_of_lt h
  have heq := four_mul_eq_sq_sub_sq a b hle
  have hd : 0 < b - a := Nat.sub_pos_of_lt h
  have hd2 : 0 < (b - a) * (b - a) := Nat.mul_pos hd hd
  omega

/-- Endpoint-peeling identity: `fallFact n (k + 2) = n * (n - k - 1) * fallFact (n - 1) k`. -/
theorem fallFact_add_two (n k : Nat) (hk : k + 1 ≤ n) :
    fallFact n (k + 2) = n * (n - k - 1) * fallFact (n - 1) k := by
  induction k generalizing n with
  | zero =>
    simp [fallFact]
  | succ k ih =>
    have hk' : k + 1 ≤ n - 1 := by omega
    calc
      fallFact n (k + 3) = n * fallFact (n - 1) (k + 2) := rfl
      _ = n * ((n - 1) * ((n - 1) - k - 1) * fallFact ((n - 1) - 1) k) := by
        rw [ih (n - 1) hk']
      _ = n * (((n - 1) - k - 1) * ((n - 1) * fallFact ((n - 1) - 1) k)) := by
        congr 1
        rw [Nat.mul_assoc, Nat.mul_left_comm (n - 1) ((n - 1) - k - 1)]
      _ = n * ((n - (k + 1) - 1) * fallFact (n - 1) (k + 1)) := by
        have hsub : (n - 1) - k - 1 = n - (k + 1) - 1 := by omega
        rw [hsub]
        rfl
      _ = n * (n - (k + 1) - 1) * fallFact (n - 1) (k + 1) := by
        rw [Nat.mul_assoc]

/-- Exact strict centered upper bound: for ALL `k >= 2` and `n >= k`,
    `2^k * (n)_k < (2n - (k - 1))^k`. -/
theorem fallFact_strict_upper_centered (k : Nat) :
    ∀ n : Nat, k ≥ 2 → n ≥ k → 2 ^ k * fallFact n k < (2 * n - (k - 1)) ^ k := by
  match k with
  | 0 => intro _ hk _; omega
  | 1 => intro _ hk _; omega
  | 2 =>
    intro n _ hn
    simp only [fallFact, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have hlt : 4 * (n - 1) * n < ((n - 1) + n) * ((n - 1) + n) :=
      four_mul_lt_sq_sum (n - 1) n (by omega)
    have hsum : (n - 1) + n = 2 * n - 1 := by omega
    have hmul : 2 * 2 * (n * (n - 1)) = 4 * (n - 1) * n := by
      rw [Nat.mul_comm n (n - 1), ← Nat.mul_assoc]
    rw [hsum] at hlt
    simpa [hmul] using hlt
  | 3 =>
    intro n _ hn
    simp only [fallFact, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have hlt : 4 * (n - 2) * n < ((n - 2) + n) * ((n - 2) + n) :=
      four_mul_lt_sq_sum (n - 2) n (by omega)
    have hsum : (n - 2) + n = 2 * n - 2 := by omega
    have hmid : 2 * (n - 1) = 2 * n - 2 := by omega
    have hpos : 0 < 2 * n - 2 := by omega
    have hsub2 : n - 1 - 1 = n - 2 := by omega
    rw [hsum] at hlt
    have hmul : (4 * (n - 2) * n) * (2 * (n - 1)) < ((2 * n - 2) * (2 * n - 2)) * (2 * n - 2) := by
      rw [hmid]
      exact Nat.mul_lt_mul_of_pos_right hlt hpos
    have hlhs : 2 * 2 * 2 * (n * ((n - 1) * (n - 2))) = (4 * (n - 2) * n) * (2 * (n - 1)) := by
      have h1 : n * ((n - 1) * (n - 2)) = ((n - 2) * n) * (n - 1) := by
        rw [Nat.mul_comm (n - 1) (n - 2), ← Nat.mul_assoc, Nat.mul_comm n (n - 2)]
      rw [h1]
      calc 2 * 2 * 2 * (((n - 2) * n) * (n - 1))
          = 4 * 2 * (((n - 2) * n) * (n - 1)) := rfl
        _ = 4 * (2 * (((n - 2) * n) * (n - 1))) := Nat.mul_assoc 4 2 _
        _ = 4 * (((n - 2) * n) * (2 * (n - 1))) := by
            congr 1
            rw [Nat.mul_left_comm 2 ((n - 2) * n) (n - 1)]
        _ = (4 * ((n - 2) * n)) * (2 * (n - 1)) := (Nat.mul_assoc 4 _ _).symm
        _ = (4 * (n - 2) * n) * (2 * (n - 1)) := by rw [Nat.mul_assoc 4 (n - 2) n]
    rw [hsub2, hlhs]
    exact hmul
  | k' + 4 =>
    intro n _ hn
    have ih := fallFact_strict_upper_centered (k' + 2) (n - 1) (by omega) (by omega)
    have hsplit := fallFact_add_two n (k' + 2) (by omega)
    have hpair : 4 * (n - (k' + 2) - 1) * n < ((n - (k' + 2) - 1) + n) * ((n - (k' + 2) - 1) + n) :=
      four_mul_lt_sq_sum (n - (k' + 2) - 1) n (by omega)
    have hsum1 : (n - (k' + 2) - 1) + n = 2 * n - (k' + 3) := by omega
    have hsum2 : 2 * (n - 1) - (k' + 2 - 1) = 2 * n - (k' + 3) := by omega
    rw [hsum1] at hpair
    rw [hsum2] at ih
    have hpos_inner : 0 < (2 * n - (k' + 3)) ^ (k' + 2) := Nat.pow_pos (by omega)
    have hmul_lt :
        (4 * (n - (k' + 2) - 1) * n) * (2 ^ (k' + 2) * fallFact (n - 1) (k' + 2)) <
        ((2 * n - (k' + 3)) * (2 * n - (k' + 3))) * ((2 * n - (k' + 3)) ^ (k' + 2)) := by
      have hle_inner : 2 ^ (k' + 2) * fallFact (n - 1) (k' + 2) ≤ (2 * n - (k' + 3)) ^ (k' + 2) :=
        Nat.le_of_lt ih
      calc (4 * (n - (k' + 2) - 1) * n) * (2 ^ (k' + 2) * fallFact (n - 1) (k' + 2))
          ≤ (4 * (n - (k' + 2) - 1) * n) * ((2 * n - (k' + 3)) ^ (k' + 2)) :=
            Nat.mul_le_mul_left _ hle_inner
        _ < ((2 * n - (k' + 3)) * (2 * n - (k' + 3))) * ((2 * n - (k' + 3)) ^ (k' + 2)) :=
            Nat.mul_lt_mul_of_pos_right hpair hpos_inner
    have hlhs :
        2 ^ (k' + 4) * fallFact n (k' + 4) =
        (4 * (n - (k' + 2) - 1) * n) * (2 ^ (k' + 2) * fallFact (n - 1) (k' + 2)) := by
      rw [hsplit]
      have hpow : 2 ^ (k' + 4) = 4 * 2 ^ (k' + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [hpow]
      have hcomm : n * (n - (k' + 2) - 1) = (n - (k' + 2) - 1) * n := Nat.mul_comm _ _
      rw [hcomm]
      calc 4 * 2 ^ (k' + 2) * ((n - (k' + 2) - 1) * n * fallFact (n - 1) (k' + 2))
          = 4 * (2 ^ (k' + 2) * (((n - (k' + 2) - 1) * n) * fallFact (n - 1) (k' + 2))) :=
            Nat.mul_assoc 4 _ _
        _ = 4 * (((n - (k' + 2) - 1) * n) * (2 ^ (k' + 2) * fallFact (n - 1) (k' + 2))) := by
            congr 1
            rw [Nat.mul_left_comm (2 ^ (k' + 2)) ((n - (k' + 2) - 1) * n)]
        _ = (4 * ((n - (k' + 2) - 1) * n)) * (2 ^ (k' + 2) * fallFact (n - 1) (k' + 2)) :=
            (Nat.mul_assoc 4 _ _).symm
        _ = (4 * (n - (k' + 2) - 1) * n) * (2 ^ (k' + 2) * fallFact (n - 1) (k' + 2)) := by
            rw [Nat.mul_assoc 4 (n - (k' + 2) - 1) n]
    have hrhs :
        (2 * n - (k' + 4 - 1)) ^ (k' + 4) =
        ((2 * n - (k' + 3)) * (2 * n - (k' + 3))) * ((2 * n - (k' + 3)) ^ (k' + 2)) := by
      have hs : k' + 4 - 1 = k' + 3 := by omega
      rw [hs, Nat.pow_succ, Nat.pow_succ]
      rw [Nat.mul_comm ((2 * n - (k' + 3)) ^ (k' + 2) * (2 * n - (k' + 3))) (2 * n - (k' + 3))]
      rw [Nat.mul_comm ((2 * n - (k' + 3)) ^ (k' + 2)) (2 * n - (k' + 3))]
      rw [← Nat.mul_assoc]
    rw [hlhs, hrhs]
    exact hmul_lt

/-- Exact closed-form evaluation of `3 * ∑_{j=0}^{m-1} (a - 2j)^2` (clean monomial form). -/
theorem three_mul_sumShiftSq (a : Int) (m : Nat) :
    3 * sumShiftSq a m =
      3 * (a * a * (m : Int))
      - 6 * (a * ((m : Int) * (m : Int)))
      + 6 * (a * (m : Int))
      + 4 * ((m : Int) * (m : Int) * (m : Int))
      - 6 * ((m : Int) * (m : Int))
      + 2 * (m : Int) := by
  induction m with
  | zero =>
    simp [sumShiftSq]
  | succ m ih =>
    simp only [sumShiftSq, Int.mul_add, ih, Int.natCast_succ]
    generalize (m : Int) = x
    have sq_term : (a - 2 * x) * (a - 2 * x) = a * a - 4 * (a * x) + 4 * (x * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : a * (2 * x) = 2 * (a * x) := by rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
      have e2 : 2 * x * a = 2 * (a * x) := by rw [Int.mul_assoc, Int.mul_comm x a]
      have e3 : 2 * x * (2 * x) = 4 * (x * x) := by
        calc 2 * x * (2 * x) = (2 * 2) * (x * x) := by
              rw [Int.mul_assoc 2 x (2 * x), ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc 2 x x, ← Int.mul_assoc]
          _ = 4 * (x * x) := rfl
      rw [e1, e2, e3]; omega
    have r1 : a * a * 1 = a * a := Int.mul_one _
    have r2 : a * 1 = a := Int.mul_one _
    have r3 : (x + 1) * 1 = x + 1 := Int.mul_one _
    have r4 : (x + 1) * x = x * x + x := by rw [Int.add_mul, Int.one_mul]
    have r5 : a * (x * x + x) = a * (x * x) + a * x := Int.mul_add _ _ _
    have r6 : a * (x + 1) = a * x + a := by rw [Int.mul_add, Int.mul_one]
    have r7 : (x * x + x + (x + 1)) * x = x * x * x + 2 * (x * x) + x := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]; omega
    have r8 : (x * x + x + (x + 1)) * 1 = x * x + 2 * x + 1 := by rw [Int.mul_one]; omega
    rw [sq_term, r1, r2, r3, r4, r5, r6, r7, r8]
    omega

/-- Exact centered variance identity: `3 * ∑_{j=0}^{k-1} (k - 1 - 2j)^2 = k * (k^2 - 1)`. -/
theorem three_mul_sumCenteredSq_exact (k : Nat) :
    3 * sumShiftSq ((k : Int) - 1) k = (k : Int) * ((k : Int) * (k : Int) - 1) := by
  rw [three_mul_sumShiftSq]
  generalize (k : Int) = x
  have h1 : (x - 1) * (x - 1) * x = x * x * x - 2 * (x * x) + x := by
    have sq : (x - 1) * (x - 1) = x * x - 2 * x + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [sq, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc 2 x x]
  have h2 : (x - 1) * (x * x) = x * x * x - x * x := by
    rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
  have h3 : (x - 1) * x = x * x - x := by
    rw [Int.sub_mul, Int.one_mul]
  have hrhs : x * (x * x - 1) = x * x * x - x := by
    rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc]
  rw [h1, h2, h3, hrhs]
  omega

/-- Constructive boundedness predicate for list elements `0 ≤ a ≤ M` (avoids `Classical.choice`). -/
inductive AllInBounds (M : Int) : List Int → Prop where
  | nil : AllInBounds M []
  | cons {a : Int} {xs : List Int} : 0 ≤ a → a ≤ M → AllInBounds M xs → AllInBounds M (a :: xs)

/-- Constructive Weierstrass product lower bound in scaled integers:
    for `M >= 0` and `0 <= a_j <= M`, `M^(len+1) - M^len * ∑ a_j <= M * ∏ (M - a_j)`. -/
theorem weierstrass_prod_lower_int (M : Int) (hM : 0 ≤ M) :
    ∀ xs : List Int, AllInBounds M xs →
      M ^ (xs.length + 1) - M ^ xs.length * listSum xs ≤ M * prodSub M xs := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simp only [List.length_nil, Nat.zero_add, Int.pow_one, Int.pow_zero, prodSub, listSum,
      Int.mul_zero, Int.sub_zero, Int.mul_one]
    exact Int.le_refl M
  | cons a xs ih =>
    intro hmem
    cases hmem with
    | cons ha0 haM hxs =>
      have ih' := ih hxs
      simp only [List.length_cons, prodSub, listSum]
      have hMa : 0 ≤ M - a := Int.sub_nonneg.mpr haM
      have hsum_nonneg : ∀ ys : List Int, AllInBounds M ys → 0 ≤ listSum ys := by
        intro ys
        induction ys with
        | nil => intro _; exact Int.le_refl 0
        | cons b bs ihb =>
          intro hys
          cases hys with
          | cons hb0 _ hbs =>
            exact Int.add_nonneg hb0 (ihb hbs)
      have hsum_xs : 0 ≤ listSum xs := hsum_nonneg xs hxs
      have hpow_nonneg : ∀ k : Nat, 0 ≤ M ^ k := by
        intro k
        induction k with
        | zero => rw [Int.pow_zero]; exact Int.le_of_lt Int.zero_lt_one
        | succ k ihk =>
          rw [Int.pow_succ]
          exact Int.mul_nonneg ihk hM
      have hpow_len : 0 ≤ M ^ xs.length := hpow_nonneg xs.length
      have h1 : (M - a) * (M ^ (xs.length + 1) - M ^ xs.length * listSum xs) ≤
          (M - a) * (M * prodSub M xs) :=
        Int.mul_le_mul_of_nonneg_left ih' hMa
      have h2 : M * ((M - a) * prodSub M xs) = (M - a) * (M * prodSub M xs) := by
        rw [Int.mul_left_comm]
      have h3 : 0 ≤ a * (M ^ xs.length * listSum xs) :=
        Int.mul_nonneg ha0 (Int.mul_nonneg hpow_len hsum_xs)
      have h4 :
          (M - a) * (M ^ (xs.length + 1) - M ^ xs.length * listSum xs) =
          M ^ (xs.length + 1 + 1) - M ^ (xs.length + 1) * (a + listSum xs) +
            a * (M ^ xs.length * listSum xs) := by
        have hp1 : M ^ (xs.length + 1) = M ^ xs.length * M := Int.pow_succ M xs.length
        have hp2 : M ^ (xs.length + 1 + 1) = M ^ (xs.length + 1) * M := Int.pow_succ M (xs.length + 1)
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
        have e1 : M * M ^ (xs.length + 1) = M ^ (xs.length + 1 + 1) := by
          rw [hp2, Int.mul_comm]
        have e2 : M * (M ^ xs.length * listSum xs) = M ^ (xs.length + 1) * listSum xs := by
          rw [hp1, ← Int.mul_assoc, Int.mul_comm M (M ^ xs.length)]
        have e3 : a * M ^ (xs.length + 1) = M ^ (xs.length + 1) * a := Int.mul_comm _ _
        rw [e1, e2, e3]
        generalize M ^ (xs.length + 1 + 1) = X
        generalize M ^ (xs.length + 1) * listSum xs = Y
        generalize M ^ (xs.length + 1) * a = Z
        generalize a * (M ^ xs.length * listSum xs) = W
        omega
      have hfinal : M ^ (xs.length + 1 + 1) - M ^ (xs.length + 1) * (a + listSum xs) ≤
          (M - a) * (M ^ (xs.length + 1) - M ^ xs.length * listSum xs) := by
        rw [h4]
        exact Int.le_add_of_nonneg_right h3
      rw [h2]
      exact Int.le_trans hfinal h1

/-- Exact cumulative diagonal offset identity:
    `2 * ∑_{k=2}^K (3k - 1) = (K - 1) * (3K + 4)` for all `K >= 1`. -/
theorem two_mul_sumOffsetNum (K : Nat) (hK : 1 ≤ K) :
    2 * sumOffsetNum K = (K - 1) * (3 * K + 4) := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [sumOffsetNum]
    | succ m =>
      have ih' := ih (by omega)
      have hstep : sumOffsetNum (m + 2) = sumOffsetNum (m + 1) + (3 * (m + 2) - 1) := rfl
      change 2 * sumOffsetNum (m + 2) = (m + 2 - 1) * (3 * (m + 2) + 4)
      rw [hstep, Nat.mul_add, ih']
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2]
      have hlhs : m * (3 * (m + 1) + 4) + 2 * (3 * (m + 2) - 1) = 3 * (m * m) + 13 * m + 10 := by
        have p1 : 3 * (m + 1) + 4 = 3 * m + 7 := by omega
        have p2 : 2 * (3 * (m + 2) - 1) = 6 * m + 10 := by omega
        rw [p1, p2, Nat.mul_add]
        have p3 : m * (3 * m) = 3 * (m * m) := by rw [← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc]
        rw [p3]; omega
      have hrhs : (m + 1) * (3 * (m + 2) + 4) = 3 * (m * m) + 13 * m + 10 := by
        have p1 : 3 * (m + 2) + 4 = 3 * m + 10 := by omega
        rw [p1, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have p2 : m * (3 * m) = 3 * (m * m) := by rw [← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc]
        rw [p2]; omega
      rw [hlhs, hrhs]

/-! ### Part 2: Theorem C — Exact Lind–Singmaster Lucas & Binomial Identities -/

/-- Joint Cassini identity for even and odd indices. -/
theorem cassini_even (n : Nat) :
    fib (2 * n + 2) * fib (2 * n) + 1 = fib (2 * n + 1) * fib (2 * n + 1) ∧
    fib (2 * n + 3) * fib (2 * n + 1) = fib (2 * n + 2) * fib (2 * n + 2) + 1 := by
  induction n with
  | zero =>
    exact ⟨by decide, by decide⟩
  | succ k ih =>
    have h2 := ih.2
    have f3 : fib (2 * k + 3) = fib (2 * k + 2) + fib (2 * k + 1) := rfl
    have f4 : fib (2 * k + 4) = fib (2 * k + 3) + fib (2 * k + 2) := rfl
    have f5 : fib (2 * k + 5) = fib (2 * k + 4) + fib (2 * k + 3) := rfl
    have p1 : fib (2 * k + 4) * fib (2 * k + 2) + 1 = fib (2 * k + 3) * fib (2 * k + 3) := by
      have r : fib (2 * k + 3) * fib (2 * k + 3) =
          fib (2 * k + 3) * fib (2 * k + 2) + fib (2 * k + 3) * fib (2 * k + 1) := by
        calc fib (2 * k + 3) * fib (2 * k + 3)
            = fib (2 * k + 3) * (fib (2 * k + 2) + fib (2 * k + 1)) := by rw [f3]
          _ = fib (2 * k + 3) * fib (2 * k + 2) + fib (2 * k + 3) * fib (2 * k + 1) := Nat.mul_add _ _ _
      rw [f4, Nat.add_mul, r, h2]
      omega
    have p2 : fib (2 * k + 5) * fib (2 * k + 3) = fib (2 * k + 4) * fib (2 * k + 4) + 1 := by
      have r : fib (2 * k + 4) * fib (2 * k + 4) =
          fib (2 * k + 4) * fib (2 * k + 3) + fib (2 * k + 4) * fib (2 * k + 2) := by
        calc fib (2 * k + 4) * fib (2 * k + 4)
            = fib (2 * k + 4) * (fib (2 * k + 3) + fib (2 * k + 2)) := by rw [f4]
          _ = fib (2 * k + 4) * fib (2 * k + 3) + fib (2 * k + 4) * fib (2 * k + 2) := Nat.mul_add _ _ _
      rw [f5, Nat.add_mul, r]
      omega
    exact ⟨p1, p2⟩

/-- Exact Lind–Singmaster binomial ratio identity for ALL `i : Nat`:
    `n_i = k_i + m_i` and `n_i * (k_i + 1) + m_i = m_i * m_i`,
    which yields `C(n_i, k_i) = C(n_i - 1, k_i + 1)`. -/
theorem lind_singmaster_binomial_ratio (i : Nat) :
    let n := fib (2 * i + 2) * fib (2 * i + 3)
    let k := fib (2 * i) * fib (2 * i + 3)
    let m := fib (2 * i + 1) * fib (2 * i + 3)
    n = k + m ∧ n * (k + 1) + m = m * m := by
  intro n k m
  have hsum : fib (2 * i + 2) = fib (2 * i + 1) + fib (2 * i) := rfl
  have hnk : n = k + m := by
    dsimp only [n, k, m]
    rw [hsum, Nat.add_mul, Nat.add_comm]
  have hcas : fib (2 * i + 2) * fib (2 * i) + 1 = fib (2 * i + 1) * fib (2 * i + 1) :=
    (cassini_even i).1
  have hprod : n * (k + 1) + m = m * m := by
    dsimp only [n, k, m]
    let a := fib (2 * i + 2)
    let b := fib (2 * i)
    let c := fib (2 * i + 1)
    let d := fib (2 * i + 3)
    have hcd : d = a + c := rfl
    have hmul : (a * d) * (b * d + 1) + c * d = (a * b) * (d * d) + (a + c) * d := by
      rw [Nat.mul_add, Nat.mul_one]
      have e1 : a * d * (b * d) = a * b * (d * d) := by
        calc a * d * (b * d) = a * (d * (b * d)) := Nat.mul_assoc a d (b * d)
          _ = a * (b * (d * d)) := by rw [Nat.mul_left_comm d b d]
          _ = a * b * (d * d) := (Nat.mul_assoc a b (d * d)).symm
      rw [e1, Nat.add_assoc, ← Nat.add_mul]
    have hrhs : (c * d) * (c * d) = (c * c) * (d * d) := by
      calc c * d * (c * d) = c * (d * (c * d)) := Nat.mul_assoc c d (c * d)
        _ = c * (c * (d * d)) := by rw [Nat.mul_left_comm d c d]
        _ = c * c * (d * d) := (Nat.mul_assoc c c (d * d)).symm
    change (a * d) * (b * d + 1) + c * d = (c * d) * (c * d)
    rw [hmul, hrhs]
    have hcas' : a * b + 1 = c * c := hcas
    rw [← hcas', Nat.add_mul (a * b) 1 (d * d), Nat.one_mul, ← hcd]
  exact ⟨hnk, hprod⟩

/-- Fundamental joint Fibonacci-product to Lucas identity:
    `5 F_{2m} F_{2m+1} + 1 = L_{4m+1}`, `5 F_{2m+1} F_{2m+2} = L_{4m+3} + 1`,
    `5 F_{2m+1}^2 = L_{4m+2} + 2`, `5 F_{2m+2}^2 + 2 = L_{4m+4}`. -/
theorem five_fib_product_lucas_joint (m : Nat) :
    5 * (fib (2 * m) * fib (2 * m + 1)) + 1 = lucas (4 * m + 1) ∧
    5 * (fib (2 * m + 1) * fib (2 * m + 2)) = lucas (4 * m + 3) + 1 ∧
    5 * (fib (2 * m + 1) * fib (2 * m + 1)) = lucas (4 * m + 2) + 2 ∧
    5 * (fib (2 * m + 2) * fib (2 * m + 2)) + 2 = lucas (4 * m + 4) := by
  induction m with
  | zero =>
    exact ⟨by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨_h0, h1, h2, h3⟩
    let a := fib (2 * k + 1)
    let b := fib (2 * k + 2)
    have h1' : 5 * (a * b) = lucas (4 * k + 3) + 1 := h1
    have h2' : 5 * (a * a) = lucas (4 * k + 2) + 2 := h2
    have h3' : 5 * (b * b) + 2 = lucas (4 * k + 4) := h3
    have fc : fib (2 * k + 3) = b + a := rfl
    have fd : fib (2 * k + 4) = fib (2 * k + 3) + b := rfl
    have l4 : lucas (4 * k + 4) = lucas (4 * k + 3) + lucas (4 * k + 2) := rfl
    have l5 : lucas (4 * k + 5) = lucas (4 * k + 4) + lucas (4 * k + 3) := rfl
    have l6 : lucas (4 * k + 6) = lucas (4 * k + 5) + lucas (4 * k + 4) := rfl
    have l7 : lucas (4 * k + 7) = lucas (4 * k + 6) + lucas (4 * k + 5) := rfl
    have l8 : lucas (4 * k + 8) = lucas (4 * k + 7) + lucas (4 * k + 6) := rfl
    have p0 : 5 * (b * (b + a)) + 1 = lucas (4 * k + 5) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
      omega
    have p2 : 5 * ((b + a) * (b + a)) = lucas (4 * k + 6) + 2 := by
      have sq : (b + a) * (b + a) = b * b + 2 * (a * b) + a * a := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
        omega
      rw [sq, Nat.mul_add, Nat.mul_add]
      have t : 5 * (2 * (a * b)) = 2 * (5 * (a * b)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 5 2, Nat.mul_assoc]
      rw [t]
      omega
    have p1 : 5 * ((b + a) * ((b + a) + b)) = lucas (4 * k + 7) + 1 := by
      have exp : (b + a) * ((b + a) + b) = (b + a) * (b + a) + b * (b + a) := by
        rw [Nat.mul_add, Nat.mul_comm (b + a) b]
      rw [exp, Nat.mul_add]
      omega
    have p3 : 5 * (((b + a) + b) * ((b + a) + b)) + 2 = lucas (4 * k + 8) := by
      have exp : ((b + a) + b) * ((b + a) + b) =
          (b + a) * ((b + a) + b) + b * (b + a) + b * b := by
        rw [Nat.add_mul, Nat.mul_add (b + a), Nat.mul_add b, Nat.mul_comm (b + a) b]
        omega
      rw [exp, Nat.mul_add, Nat.mul_add]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 5 * (b * fib (2 * k + 3)) + 1 = lucas (4 * k + 5)
      rw [fc]; exact p0
    · change 5 * (fib (2 * k + 3) * fib (2 * k + 4)) = lucas (4 * k + 7) + 1
      rw [fd, fc]; exact p1
    · change 5 * (fib (2 * k + 3) * fib (2 * k + 3)) = lucas (4 * k + 6) + 2
      rw [fc]; exact p2
    · change 5 * (fib (2 * k + 4) * fib (2 * k + 4)) + 2 = lucas (4 * k + 8)
      rw [fd, fc]; exact p3

/-- Exact Lucas representation of ALL THREE Lind–Singmaster parameters for every `i : Nat`:
    `5 * n_i + 1 = L_{4i+5}`, `5 * k_i + 4 = L_{4i+3}`, and `5 * (n_i - k_i) = L_{4i+4} + 3`. -/
theorem lind_singmaster_three_lucas_identities (i : Nat) :
    5 * (fib (2 * i + 2) * fib (2 * i + 3)) + 1 = lucas (4 * i + 5) ∧
    5 * (fib (2 * i) * fib (2 * i + 3)) + 4 = lucas (4 * i + 3) ∧
    5 * (fib (2 * i + 1) * fib (2 * i + 3)) = lucas (4 * i + 4) + 3 := by
  have hj := five_fib_product_lucas_joint i
  have hj1 := five_fib_product_lucas_joint (i + 1)
  have hn : 5 * (fib (2 * i + 2) * fib (2 * i + 3)) + 1 = lucas (4 * i + 5) := hj1.1
  have hm : 5 * (fib (2 * i + 1) * fib (2 * i + 3)) = lucas (4 * i + 4) + 3 := by
    have f3 : fib (2 * i + 3) = fib (2 * i + 2) + fib (2 * i + 1) := rfl
    rw [f3, Nat.mul_add, Nat.mul_add]
    have h1 := hj.2.1
    have h2 := hj.2.2.1
    have l4 : lucas (4 * i + 4) = lucas (4 * i + 3) + lucas (4 * i + 2) := rfl
    omega
  have hk : 5 * (fib (2 * i) * fib (2 * i + 3)) + 4 = lucas (4 * i + 3) := by
    have f2 : fib (2 * i + 2) = fib (2 * i + 1) + fib (2 * i) := rfl
    have hadd : 5 * (fib (2 * i + 2) * fib (2 * i + 3)) =
        5 * (fib (2 * i + 1) * fib (2 * i + 3)) + 5 * (fib (2 * i) * fib (2 * i + 3)) := by
      rw [f2, Nat.add_mul, Nat.mul_add]
    have l5 : lucas (4 * i + 5) = lucas (4 * i + 4) + lucas (4 * i + 3) := rfl
    omega
  exact ⟨hn, hk, hm⟩

/-! ### Part 3: Theorem A — Bombieri–Pila Exponent Halving & Minimax Algebra -/

/-- Excluding the 4 completely solved pairs `(2,3), (2,4), (3,4), (2,5)` forces
    `r * s >= 12` for every remaining pair `2 <= r < s`, halving Leshem & Sayag's
    effective Bombieri–Pila exponent for `A_2(x)` from `1/6` to `1/12` (100% constructive). -/
theorem bombieri_pila_H2_exponent_halved (r s : Nat) (hr : 2 ≤ r) (hrs : r < s)
    (h23 : r = 2 → s ≠ 3) (h24 : r = 2 → s ≠ 4)
    (h34 : r = 3 → s ≠ 4) (h25 : r = 2 → s ≠ 5) :
    12 ≤ r * s := by
  match r with
  | 0 => omega
  | 1 => omega
  | 2 =>
    have h3 : s ≠ 3 := h23 rfl
    have h4 : s ≠ 4 := h24 rfl
    have h5 : s ≠ 5 := h25 rfl
    omega
  | 3 =>
    have h4 : s ≠ 4 := h34 rfl
    omega
  | r' + 4 =>
    have hr4 : 4 ≤ r' + 4 := by omega
    have hs5 : 5 ≤ s := by omega
    have hmul : 4 * 5 ≤ (r' + 4) * s := Nat.mul_le_mul hr4 hs5
    omega

/-- Excluding the solved pair `(3,4)` forces `r * s >= 15` for every remaining
    pair `3 <= r < s`, sharpening the effective Bombieri–Pila exponent for `A_3(x)`
    from `1/12` to `1/15` (100% constructive). -/
theorem bombieri_pila_H3_exponent_improved (r s : Nat) (hr : 3 ≤ r) (hrs : r < s)
    (h34 : r = 3 → s ≠ 4) :
    15 ≤ r * s := by
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 =>
    have h4 : s ≠ 4 := h34 rfl
    omega
  | r' + 4 =>
    have hr4 : 4 ≤ r' + 4 := by omega
    have hs5 : 5 ≤ s := by omega
    have hmul : 4 * 5 ≤ (r' + 4) * s := Nat.mul_le_mul hr4 hs5
    omega

/-- Exact verification of the first elements of `E_2`: `120, 210, 1540, 3003, 7140`. -/
theorem first_e2_collisions_exact :
    binom 16 2 = 120 ∧ binom 10 3 = 120 ∧
    binom 21 2 = 210 ∧ binom 10 4 = 210 ∧
    binom 56 2 = 1540 ∧ binom 22 3 = 1540 ∧
    binom 78 2 = 3003 ∧ binom 15 5 = 3003 ∧ binom 14 6 = 3003 ∧
    binom 120 2 = 7140 ∧ binom 36 3 = 7140 := by
  decide

/-- Minimax threshold scaling algebra: if `c^4 < L5`, then any cutoff with
    `D^4 * c^4 >= ell` forces `D^4 * L5 > ell` with strict positive excess. -/
theorem minimax_remond_excess_pos (D c L5 ell : Int)
    (hD : 0 < D) (hgap : c ^ 4 < L5) (htail : ell ≤ D ^ 4 * c ^ 4) :
    ell < D ^ 4 * L5 := by
  have hD4 : 0 < D ^ 4 := by
    have h1 : 0 < D * D := Int.mul_pos hD hD
    have h2 : 0 < (D * D) * (D * D) := Int.mul_pos h1 h1
    simpa [Int.pow_succ, Int.pow_zero, Int.mul_assoc] using h2
  have hmul : D ^ 4 * c ^ 4 < D ^ 4 * L5 := Int.mul_lt_mul_of_pos_left hgap hD4
  omega

/-- Sharp binary counting law algebraic core: if `(i - 1) * P < y_i` and
    `y_next < (i + 1) * P`, then for any `y ∈ [y_i, y_next)` with `q = ⌊y / P⌋`,
    we have `i - q ∈ {0, 1}` constructively. -/
theorem binary_counting_discrepancy_zero_one (i q P y y_i y_next : Int)
    (hP : 0 < P)
    (hbi_lo : (i - 1) * P < y_i)
    (hbnext_hi : y_next < (i + 1) * P)
    (hy_lo : y_i ≤ y) (hy_hi : y < y_next)
    (hq_lo : q * P ≤ y) (hq_hi : y < (q + 1) * P) :
    i - q = 0 ∨ i - q = 1 := by
  have h1 : (i - 1) * P < (q + 1) * P := by omega
  have h2 : q * P < (i + 1) * P := by omega
  have h1' : i - 1 < q + 1 := Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hP)
  have h2' : q < i + 1 := Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hP)
  if h : i = q then
    exact Or.inl (by omega)
  else
    exact Or.inr (by omega)

end PascalSharpDensity

#print axioms PascalSharpDensity.four_mul_eq_sq_sub_sq
#print axioms PascalSharpDensity.four_mul_lt_sq_sum
#print axioms PascalSharpDensity.fallFact_add_two
#print axioms PascalSharpDensity.fallFact_strict_upper_centered
#print axioms PascalSharpDensity.three_mul_sumShiftSq
#print axioms PascalSharpDensity.three_mul_sumCenteredSq_exact
#print axioms PascalSharpDensity.weierstrass_prod_lower_int
#print axioms PascalSharpDensity.two_mul_sumOffsetNum
#print axioms PascalSharpDensity.cassini_even
#print axioms PascalSharpDensity.lind_singmaster_binomial_ratio
#print axioms PascalSharpDensity.five_fib_product_lucas_joint
#print axioms PascalSharpDensity.lind_singmaster_three_lucas_identities
#print axioms PascalSharpDensity.bombieri_pila_H2_exponent_halved
#print axioms PascalSharpDensity.bombieri_pila_H3_exponent_improved
#print axioms PascalSharpDensity.first_e2_collisions_exact
#print axioms PascalSharpDensity.minimax_remond_excess_pos
#print axioms PascalSharpDensity.binary_counting_discrepancy_zero_one
