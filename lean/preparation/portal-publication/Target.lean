import Mathlib.Basic.Real.Basic

/-- The maximum of the two coordinates other than `i`, using cyclic indices. -/
noncomputable def AgyingiGabaIsbell.otherMax (g : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  max (g (i + 1)) (g (i + 2))

/-- The cube points whose maximum is attained at least twice, as in Lemma 5.1. -/
def AgyingiGabaIsbell.IsPoint (g : Fin 3 → ℝ) : Prop :=
  ∀ i, (0 ≤ g i ∧ g i ≤ 1) ∧ g i ≤ AgyingiGabaIsbell.otherMax g i

def AgyingiGabaIsbell.Point : Type :=
  {g : Fin 3 → ℝ // AgyingiGabaIsbell.IsPoint g}

/-- The specialization order of the directed distance in Lemma 5.1. -/
def AgyingiGabaIsbell.Specializes (g h : Fin 3 → ℝ) : Prop :=
  ∀ i, h i ≤ g i

/-- On hull points, the meet in the reverse coordinatewise order. -/
noncomputable def AgyingiGabaIsbell.meet (g h : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => max (g i) (h i)

/-- On hull points, the join is the coordinatewise minimum capped by the other coordinates. -/
noncomputable def AgyingiGabaIsbell.join (g h : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let m : Fin 3 → ℝ := fun i => min (g i) (h i)
  fun i => min (m i) (AgyingiGabaIsbell.otherMax m i)

open AgyingiGabaIsbell

/-- Agyingi and Gaba, arXiv:2611.32417v2, Problem 8.4, first question. -/
def wishpool_target_prop : Prop :=
  ∀ a b c : Point, Specializes a.val c.val →
    join a.val (meet b.val c.val) = meet (join a.val b.val) c.val
