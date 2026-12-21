import Std

/-!
The finite incidence bound for the averaging operators on C[0, ω^ω].

Read the elements of the tail which belong to a chosen interval in increasing
order. Record for each such element the zero-based indices of its block and
its interval. The same pair can occur repeatedly. Since neither index ever
decreases, a pair that has been left cannot recur. Each run of equal pairs
therefore corresponds to one non-empty intersection.
-/

namespace ClosedIdeals

/-- Both indices are non-decreasing and every entry is in the grid. -/
def GridTrace (m k : Nat) (ps : List (Nat × Nat)) : Prop :=
  ps.Pairwise (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧
  ∀ p ∈ ps, p.1 < m ∧ p.2 < k

/-- Number of changes after the current pair. -/
def changes : Nat × Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | p, q :: qs => (if p = q then 0 else 1) + changes q qs

/-- Count a non-empty intersection just once, no matter how many witnesses it has. -/
def incidenceCount : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => 1 + changes p ps

private theorem changes_bound {m k : Nat} (p : Nat × Nat) (ps : List (Nat × Nat))
    (h : GridTrace m k (p :: ps)) :
    p.1 + p.2 + 2 + changes p ps ≤ m + k ∧ changes p ps ≤ ps.length := by
  induction ps generalizing p with
  | nil =>
    have hp := h.2 p (by simp)
    simp only [changes, List.length_nil]
    omega
  | cons q qs ih =>
    have hstep := (List.pairwise_cons.mp h.1).1 q (by simp)
    have htail : GridTrace m k (q :: qs) := by
      exact ⟨(List.pairwise_cons.mp h.1).2,
        fun r hr => h.2 r (List.mem_cons_of_mem p hr)⟩
    have hq := ih q htail
    simp only [changes, List.length_cons]
    by_cases heq : p = q
    · subst q
      simp only [↓reduceIte]
      omega
    · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) :=
        fun e => heq (Prod.ext e.1 e.2)
      simp only [if_neg heq]
      omega

/-- Each change uses up a unit of the sum of indices and at least one entry. -/
theorem incidence_bound {m k : Nat} {ps : List (Nat × Nat)}
    (h : GridTrace m k ps) :
    incidenceCount ps ≤ m + k - 1 ∧ incidenceCount ps ≤ ps.length := by
  cases ps with
  | nil =>
    simp [incidenceCount]
  | cons p ps =>
    have hc := changes_bound p ps h
    simp only [incidenceCount, List.length_cons]
    omega

/-- The two bounds in the paper, starting from the ordered list of witnesses.
The functions assigning a block and an interval need only be monotone on the
chosen witnesses. The size hypothesis bounds the tail, not the number of
distinct pairs. -/
theorem intersection_bound {m k : Nat} (block window : Nat → Nat)
    (xs : List Nat) (ordered : xs.Pairwise (fun a b => a < b))
    (size : xs.length ≤ m * m)
    (bounds : ∀ a ∈ xs, block a < m ∧ window a < k)
    (monotone : ∀ a ∈ xs, ∀ b ∈ xs, a < b →
      block a ≤ block b ∧ window a ≤ window b) :
    incidenceCount (xs.map (fun x => (block x, window x))) ≤ m + k - 1 ∧
    incidenceCount (xs.map (fun x => (block x, window x))) ≤ m * m := by
  have trace : GridTrace m k (xs.map (fun x => (block x, window x))) := by
    constructor
    · apply List.pairwise_map.mpr
      exact ordered.imp_of_mem (fun ha hb hab => monotone _ ha _ hb hab)
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact bounds a ha
  have hc := incidence_bound trace
  exact ⟨hc.1, Nat.le_trans hc.2 (by simpa only [List.length_map] using size)⟩


/-- The run count really is the size of a duplicate-free list containing
exactly the recorded pairs. This uses monotonicity to exclude a return to
the initial pair after a change. -/
theorem incidenceCount_spec {m k : Nat} {ps : List (Nat × Nat)}
    (h : GridTrace m k ps) :
    ∃ qs : List (Nat × Nat), qs.Nodup ∧ (∀ r, r ∈ qs ↔ r ∈ ps) ∧
                           qs.length = incidenceCount ps := by
  induction ps with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl, rfl⟩
  | cons p ps ih =>
    cases ps with
    | nil => exact ⟨[p], by simp, fun _ => Iff.rfl, rfl⟩
    | cons q qs =>
      have htail : GridTrace m k (q :: qs) :=
        ⟨h.1.of_cons, fun r hr => h.2 r (List.mem_cons_of_mem p hr)⟩
      obtain ⟨ds, hnodup, hmem, hlen⟩ := ih htail
      by_cases heq : p = q
      · subst q
        refine ⟨ds, hnodup, ?_, ?_⟩
        · intro r
          rw [hmem]
          simp
        · simpa [incidenceCount, changes] using hlen
      · have hp : p ∉ q :: qs := by
          intro hocc
          rcases List.mem_cons.mp hocc with hsame | hlater
          · exact heq hsame
          · have hpq := (List.pairwise_cons.mp h.1).1 q (by simp)
            have hqp := (List.pairwise_cons.mp htail.1).1 p hlater
            exact heq (Prod.ext (Nat.le_antisymm hpq.1 hqp.1)
              (Nat.le_antisymm hpq.2 hqp.2))
        have hnew : p ∉ ds := fun hx => hp ((hmem p).mp hx)
        refine ⟨p :: ds, List.nodup_cons.mpr ⟨hnew, hnodup⟩, ?_, ?_⟩
        · intro r
          rw [List.mem_cons, hmem, ← List.mem_cons]
        · simp only [List.length_cons, hlen, incidenceCount, changes, if_neg heq]
          omega

end ClosedIdeals
