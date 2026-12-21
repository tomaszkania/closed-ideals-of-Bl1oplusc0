import Std

/-!
Backward induction for the iterated functionals in the ordinal argument.

A good prefix admits all sufficiently large next indices, with the threshold
allowed to depend on the whole prefix. A scalar bound on all good leaves is
therefore inherited by the iterated functional at the root. The innermost
application of the functional is in the last variable.

The analytic input is explicit. For a closed ball, `PreservesEventually` says
that an eventually ball-valued sequence has its generalised limit in the ball.
Such sequences are bounded, so one may extend a functional on bounded sequences
arbitrarily to the other sequences for this argument.
-/

namespace ClosedIdeals.Iteration

universe u
variable {α : Type u}

/-- The only property of the scalar functional used to pass a bound through one step. -/
def PreservesEventually (L : (Nat → α) → α) (small : α → Prop) : Prop :=
  ∀ f : Nat → α, (∃ N, ∀ n, N ≤ n → small (f n)) → small (L f)

/-- A finite tree of admissible prefixes, starting from the empty list. -/
structure PrefixTree (depth : Nat) (good : List Nat → Prop) : Prop where
  root : good []
  extend : ∀ xs, good xs → xs.length < depth →
    ∃ N, ∀ n, N ≤ n → good (xs ++ [n])

/-- Apply `L` to each remaining variable in reverse order after fixing `xs`. -/
def nested (L : (Nat → α) → α) (leaf : List Nat → α) : Nat → List Nat → α
  | 0, xs => leaf xs
  | k + 1, xs => L (fun n => nested L leaf k (xs ++ [n]))

variable {L : (Nat → α) → α} {leaf : List Nat → α} {small : α → Prop}
variable {depth : Nat} {good : List Nat → Prop}

/-- At any admissible prefix the remaining iterates inherit the leaf estimate. -/
theorem nested_of_prefix (tree : PrefixTree depth good)
    (stable : PreservesEventually L small)
    (bound : ∀ ys, good ys → ys.length = depth → small (leaf ys))
    (k : Nat) (xs : List Nat) (hx : good xs) (hlen : xs.length + k = depth) :
    small (nested L leaf k xs) := by
  induction k generalizing xs with
  | zero =>
    exact bound xs hx (by omega)
  | succ k ih =>
    obtain ⟨N, admissible⟩ := tree.extend xs hx (by omega)
    rw [nested]
    apply stable
    refine ⟨N, fun n hn => ?_⟩
    apply ih (xs ++ [n]) (admissible n hn)
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The estimate after taking all the iterated limits. -/
theorem nested_bound (tree : PrefixTree depth good)
    (stable : PreservesEventually L small)
    (bound : ∀ ys, good ys → ys.length = depth → small (leaf ys)) :
    small (nested L leaf depth []) :=
  nested_of_prefix tree stable bound depth [] tree.root (Nat.zero_add depth)

/-- On a generator the common value on admissible tuples is recovered exactly,
provided the scalar functional agrees with limits of eventually constant sequences. -/
theorem nested_exact (tree : PrefixTree depth good)
    (regular : ∀ (f : Nat → α) (a : α), (∃ N, ∀ n, N ≤ n → f n = a) → L f = a)
    (a : α) (constant : ∀ ys, good ys → ys.length = depth → leaf ys = a) :
    nested L leaf depth [] = a :=
  nested_bound (small := fun x => x = a) tree (fun f hf => regular f a hf) constant

/-- Strictly increasing tuples above the initial threshold. -/
def increasingAfter (start : Nat) (xs : List Nat) : Prop :=
  (start :: xs).Pairwise (fun i j => i < j)

private theorem bounded_indices (xs : List Nat) : ∃ N, ∀ i ∈ xs, i < N := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons j ys ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + j + 1, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · have := hN i h
      omega

/-- In particular, take both `start` and `depth` equal to r² for the test at scale r. -/
theorem increasing_tree (start depth : Nat) :
    PrefixTree depth (increasingAfter start) where
  root := by simp [increasingAfter]
  extend xs hx _ := by
    obtain ⟨N, hN⟩ := bounded_indices (start :: xs)
    refine ⟨N, fun n hn => ?_⟩
    change ((start :: xs) ++ [n]).Pairwise (fun i j => i < j)
    refine List.pairwise_append.mpr ⟨hx, by simp, ?_⟩
    intro i hi j hj
    have := hN i hi
    have h : j = n := by simpa using hj
    omega

end ClosedIdeals.Iteration
