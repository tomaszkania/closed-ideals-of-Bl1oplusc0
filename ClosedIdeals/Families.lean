import Std

/-!
The common argument from the estimates for a missing block to an antichain.

A subset is represented by its predicate. The proof uses no cardinal arithmetic.
It constructs an almost disjoint family indexed by all binary sequences and an
antichain indexed by all Boolean functions on the set of binary sequences.

The analytic hypotheses are explicit fields of `Tests`. In particular this file
does not postulate separation from a closed ideal. It derives that separation
from estimates on one two-sided multiple and the triangle inequality for tests.
-/

namespace ClosedIdeals.Families

/-- Each support is unbounded, and two distinct supports have bounded intersection. -/
structure AlmostDisjoint {Γ : Type} (block : Γ → Nat → Prop) : Prop where
  unbounded : ∀ i N, ∃ n, N ≤ n ∧ block i n
  apart : ∀ i j, i ≠ j → ∃ N, ∀ n, N ≤ n → block i n → ¬block j n

/--
In the application, `E` is the operator space, and `L` and `R` are the types of
left and right multipliers. The intended meanings of the two relations are

* `close k x y` means that the norm of the difference is less than 2^(-k-1).
* `small n k y` means that the modulus of the n-th test on y is at most 2^(-k-1).

The last field follows if the tests are contractive and the n-th test has value
one on every generator whose support contains n. The estimate `missing` is only
required for fixed multipliers, with no uniform bound on their norms.
-/
structure Tests (Γ E L R : Type) [Zero E] [Add E] (block : Γ → Nat → Prop) where
  gen : Γ → E
  mul : L → E → R → E
  identity : ∀ i, ∃ a b, mul a (gen i) b = gen i
  close : Nat → E → E → Prop
  refl : ∀ k x, close k x x
  small : Nat → Nat → E → Prop
  atZero : ∀ n k, small n k 0
  sum : ∀ n k x y, small n (k + 1) x → small n (k + 1) y → small n k (x + y)
  missing : ∀ a i b k, ∃ N, ∀ n, N ≤ n → ¬block i n → small n k (mul a (gen i) b)
  detects : ∀ i n y, block i n → small n 0 y → ¬close 0 (gen i) y

section Abstract

variable {Γ E L R : Type} [Zero E] [Add E] {block : Γ → Nat → Prop}
variable (T : Tests Γ E L R block)

/-- Finite sums of two-sided multiples. Scalars can be absorbed in the left multiplier. -/
inductive Combination (H : Γ → Prop) : E → Prop where
  | zero : Combination H 0
  | atom (a : L) (i : Γ) (b : R) : H i → Combination H (T.mul a (T.gen i) b)
  | add {x y : E} : Combination H x → Combination H y → Combination H (x + y)

/-- Closure described by approximation at every dyadic precision. -/
def generated (H : Γ → Prop) (x : E) : Prop :=
  ∀ k, ∃ y, Combination T H y ∧ T.close k x y

/-- An omitted generator sees every fixed sum become small along its own support. -/
theorem combination_small (ad : AlmostDisjoint block) {H : Γ → Prop} {i : Γ}
    (hi : ¬ H i) {y : E} (hy : Combination T H y) (k : Nat) :
    ∃ N, ∀ n, N ≤ n → block i n → T.small n k y := by
  induction hy generalizing k with
  | zero => exact ⟨0, fun n _ _ => T.atZero n k⟩
  | atom a j b hj =>
    have hne : i ≠ j := by
      intro h
      exact hi (h.symm ▸ hj)
    obtain ⟨N, hN⟩ := ad.apart i j hne
    obtain ⟨M, hM⟩ := T.missing a j b k
    exact ⟨max N M, fun n hn hin =>
      hM n (Nat.max_le.mp hn).2 (hN n (Nat.max_le.mp hn).1 hin)⟩
  | add hx hy ix iy =>
    obtain ⟨N, hN⟩ := ix (k + 1)
    obtain ⟨M, hM⟩ := iy (k + 1)
    exact ⟨max N M, fun n hn hin =>
      T.sum n k _ _ (hN n (Nat.max_le.mp hn).1 hin) (hM n (Nat.max_le.mp hn).2 hin)⟩

/-- No finite sum built from the other generators can even approximate at level zero. -/
theorem separated (ad : AlmostDisjoint block) {H : Γ → Prop} {i : Γ}
    (hi : ¬ H i) {y : E} (hy : Combination T H y) : ¬T.close 0 (T.gen i) y := by
  obtain ⟨N, hN⟩ := combination_small T ad hi hy 0
  obtain ⟨n, hn, hin⟩ := ad.unbounded i N
  exact T.detects i n y hin (hN n hn hin)

/-- The closed ideal remembers exactly which generators were used. -/
theorem membership (ad : AlmostDisjoint block) (H : Γ → Prop) (i : Γ) :
    generated T H (T.gen i) ↔ H i := by
  constructor
  · intro h
    obtain ⟨y, hy, near⟩ := h 0
    exact Classical.byContradiction fun hi => separated T ad hi hy near
  · intro hi k
    obtain ⟨a, b, hab⟩ := T.identity i
    exact ⟨T.gen i, hab ▸ Combination.atom a i b hi, T.refl k _⟩

/-- Inclusion of the closed ideals is equivalent to inclusion of the indexing sets. -/
theorem order_embedding (ad : AlmostDisjoint block) (H J : Γ → Prop) :
    (∀ x, generated T H x → generated T J x) ↔ (∀ i, H i → J i) := by
  constructor
  · intro h i hi
    exact (membership T ad J i).mp (h _ ((membership T ad H i).mpr hi))
  · intro h x hx k
    obtain ⟨y, hy, hxy⟩ := hx k
    refine ⟨y, ?_, hxy⟩
    clear hxy
    induction hy with
    | zero => exact .zero
    | atom a i b hi => exact .atom a i b (h i hi)
    | add _ _ ix iy => exact .add ix iy

end Abstract

/-- The graph of a Boolean choice selects exactly one index from each pair. -/
def selection {A : Type} (f : A → Bool) (x : A × Bool) : Prop := f x.1 = x.2

theorem incomparable {A E L R : Type} [Zero E] [Add E]
    {block : (A × Bool) → Nat → Prop} (T : Tests (A × Bool) E L R block)
    (ad : AlmostDisjoint block) (f g : A → Bool) (hne : f ≠ g) :
    (¬ ∀ x, generated T (selection f) x → generated T (selection g) x) ∧
    (¬ ∀ x, generated T (selection g) x → generated T (selection f) x) := by
  constructor
  · intro h
    have incl := (order_embedding T ad _ _).mp h
    exact hne (funext fun a => (incl (a, f a) rfl).symm)
  · intro h
    have incl := (order_embedding T ad _ _).mp h
    exact hne (funext fun a => incl (a, g a) rfl)

/-- A binary sequence together with a label identifying one member of a pair. -/
abbrev Branch := (Nat → Bool) × Bool

/-- Prepend the choice bit to the sequence. -/
def digit (i : Branch) : Nat → Bool
  | 0 => i.2
  | k + 1 => i.1 k

/-- A leading one followed by the first n digits. The leading one records length. -/
def code (i : Branch) : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * code i k + (digit i k).toNat

private theorem code_growth (i : Branch) (n : Nat) : n < code i n := by
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code]; omega

private theorem code_mono (i : Branch) {n m : Nat} (h : n ≤ m) : code i n ≤ code i m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [code]; omega

private theorem decode {i j : Branch} {n m : Nat} (h : code i n = code j m) :
    n = m ∧ ∀ k, k < n → digit i k = digit j k := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have := code_growth j m
      rw [code, code] at h
      omega
  | succ n ih =>
    cases m with
    | zero =>
      have := code_growth i n
      rw [code, code] at h
      omega
    | succ m =>
      rw [code, code] at h
      have hh : code i n = code j m ∧ digit i n = digit j m := by
        cases hi : digit i n <;> cases hj : digit j m <;>
          simp [hi, hj, Bool.toNat] at h ⊢ <;> omega
      obtain ⟨rfl, hd⟩ := ih hh.1
      refine ⟨rfl, fun k hk => ?_⟩
      by_cases he : k = n
      · exact he.symm ▸ hh.2
      · exact hd k (by omega)

/-- Support of a branch, viewed as the set of its coded finite prefixes. -/
def prefixes (i : Branch) (n : Nat) : Prop := ∃ k, code i k = n

theorem prefixes_almostDisjoint : AlmostDisjoint prefixes := by
  constructor
  · intro i N
    exact ⟨code i N, Nat.le_of_lt (code_growth i N), N, rfl⟩
  · intro i j hne
    have diff : ∃ k, digit i k ≠ digit j k := by
      apply Classical.byContradiction
      intro h
      have hd : ∀ k, digit i k = digit j k :=
        fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
      exact hne (Prod.ext (funext fun k => hd (k+1)) (hd 0))
    obtain ⟨k, hk⟩ := diff
    refine ⟨code i k + 1, ?_⟩
    rintro n hn ⟨s, hs⟩ ⟨t, ht⟩
    have hks : k < s := by
      by_cases h : s ≤ k
      · have := code_mono i h
        omega
      · omega
    exact hk ((decode (hs.trans ht.symm)).2 k hks)

/-- Distinct Boolean functions on binary sequences give incomparable ideals. -/
theorem binary_antichain {E L R : Type} [Zero E] [Add E]
    (T : Tests Branch E L R prefixes) (f g : (Nat → Bool) → Bool) (hne : f ≠ g) :
    (¬ ∀ x, generated T (selection f) x → generated T (selection g) x) ∧
    (¬ ∀ x, generated T (selection g) x → generated T (selection f) x) :=
  incomparable T prefixes_almostDisjoint f g hne

end ClosedIdeals.Families
