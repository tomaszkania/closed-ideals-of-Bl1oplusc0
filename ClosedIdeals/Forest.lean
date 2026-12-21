import Std

/-!
The forest step in the signed matrix construction.

A finite bipartite graph is described by a relation on row and column
indices. We use the leaf characterisation of forests. A finite list covering
the edges is enough, even if it has duplicates or contains extra positions.
The claims concern the support before any row or column is repeated.
-/

namespace ClosedIdeals

variable {R C : Type}

/-- Every non-empty subgraph has an edge incident with a leaf. -/
def IsForest (E : R → C → Prop) : Prop :=
  ∀ H : R → C → Prop, (∀ r c, H r c → E r c) → (∃ r c, H r c) →
    ∃ r c, H r c ∧ ((∀ j, H r j → j = c) ∨ (∀ i, H i c → i = r))

/-- True assigns an edge to its row, false to its column. -/
def IsOrientation (E : R → C → Prop) (tag : R → C → Bool) : Prop :=
  (∀ i j k, E i j → E i k → tag i j = true → tag i k = true → j = k) ∧
  (∀ j i k, E i j → E k j → tag i j = false → tag k j = false → i = k)

/-- Orient the edges so that at most one edge leaves any vertex. -/
theorem forest_orientation (E : R → C → Prop) (forest : IsForest E)
    (edges : List (R × C)) (covers : ∀ i j, E i j → (i, j) ∈ edges) :
    ∃ tag, IsOrientation E tag := by
  classical
  by_cases hn : ∃ i j, E i j
  · obtain ⟨r, c, he, leaf⟩ := forest E (fun _ _ h => h) hn
    let H := fun i j => E i j ∧ (i, j) ≠ (r, c)
    have sub : IsForest H :=
      fun G h => forest G (fun i j e => (h i j e).1)
    have coverH : ∀ i j, H i j → (i, j) ∈ edges.erase (r, c) := by
      intro i j h
      exact (List.mem_erase_of_ne h.2).mpr (covers i j h.1)
    obtain ⟨tag, row, col⟩ :=
      forest_orientation H sub (edges.erase (r, c)) coverH
    rcases leaf with hl | hl
    · refine ⟨fun i j => if i = r then true else tag i j, ?_, ?_⟩
      · intro i j k hj hk tj tk
        by_cases hi : i = r
        · subst i
          exact (hl j hj).trans (hl k hk).symm
        · simp only [if_neg hi] at tj tk
          exact row i j k ⟨hj, by simp [hi]⟩ ⟨hk, by simp [hi]⟩ tj tk
      · intro j i k hi hk ti tk
        have ir : i ≠ r := by intro h; simp [h] at ti
        have kr : k ≠ r := by intro h; simp [h] at tk
        simp only [if_neg ir, if_neg kr] at ti tk
        exact col j i k ⟨hi, by simp [ir]⟩ ⟨hk, by simp [kr]⟩ ti tk
    · refine ⟨fun i j => if j = c then false else tag i j, ?_, ?_⟩
      · intro i j k hj hk tj tk
        have jc : j ≠ c := by intro h; simp [h] at tj
        have kc : k ≠ c := by intro h; simp [h] at tk
        simp only [if_neg jc, if_neg kc] at tj tk
        exact row i j k ⟨hj, by simp [jc]⟩ ⟨hk, by simp [kc]⟩ tj tk
      · intro j i k hi hk ti tk
        by_cases hj : j = c
        · subst j
          exact (hl i hi).trans (hl k hk).symm
        · simp only [if_neg hj] at ti tk
          exact col j i k ⟨hi, by simp [hj]⟩ ⟨hk, by simp [hj]⟩ ti tk
  · exact ⟨fun _ _ => false,
      fun i j _ h => (hn ⟨i, j, h⟩).elim,
      fun j i _ h => (hn ⟨i, j, h⟩).elim⟩
termination_by edges.length
decreasing_by
  classical
  have hm := covers r c he
  rw [List.length_erase_of_mem hm]
  have := List.length_pos_of_mem hm
  omega

/-- Split a matrix supported on the forest into disjoint parts. The first
part has at most one non-zero entry per row and the second has at most one
per column. The scalar hypotheses are just the two additive identity laws. -/
theorem forest_matrix_split {α : Type} [Zero α] [Add α]
    (addZero : ∀ a : α, a + 0 = a) (zeroAdd : ∀ a : α, 0 + a = a)
    (E : R → C → Prop) (forest : IsForest E)
    (edges : List (R × C)) (covers : ∀ i j, E i j → (i, j) ∈ edges)
    (W : R → C → α) (support : ∀ i j, W i j ≠ 0 → E i j) :
    ∃ L K : R → C → α,
      (∀ i j, W i j = L i j + K i j) ∧
      (∀ i j, L i j = 0 ∨ K i j = 0) ∧
      (∀ i j k, L i j ≠ 0 → L i k ≠ 0 → j = k) ∧
      (∀ j i k, K i j ≠ 0 → K k j ≠ 0 → i = k) := by
  obtain ⟨tag, row, col⟩ := forest_orientation E forest edges covers
  refine ⟨fun i j => if tag i j then W i j else 0,
    fun i j => if tag i j then 0 else W i j, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases t : tag i j <;> simp [t, addZero, zeroAdd]
  · intro i j
    cases t : tag i j <;> simp [t]
  · intro i j k hj hk
    have tj : tag i j = true := by cases h : tag i j <;> simp [h] at hj ⊢
    have tk : tag i k = true := by cases h : tag i k <;> simp [h] at hk ⊢
    simp only [tj, tk, ↓reduceIte] at hj hk
    exact row i j k (support i j hj) (support i k hk) tj tk
  · intro j i k hi hk
    have ti : tag i j = false := by cases h : tag i j <;> simp [h] at hi ⊢
    have tk : tag k j = false := by cases h : tag k j <;> simp [h] at hk ⊢
    simp [ti, tk] at hi hk
    exact col j i k (support i j hi) (support k j hk) ti tk

end ClosedIdeals
