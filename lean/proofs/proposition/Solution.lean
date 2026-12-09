import Target

open AgyingiGabaIsbell

private theorem rotateOnce (i : Fin 3) : i + 1 + 1 = i + 2 := by
  revert i
  decide

private theorem rotateLeft (i : Fin 3) : i + 1 + 2 = i := by
  revert i
  decide

private theorem rotateRight (i : Fin 3) : i + 2 + 1 = i := by
  revert i
  decide

private theorem rotateTwice (i : Fin 3) : i + 2 + 2 = i + 1 := by
  revert i
  decide

/-- When the other maximum exceeds coordinate `i`, both other coordinates attain it. -/
private theorem otherCoordinatesTie (c : Point) (i : Fin 3)
    (hlt : c.val i < otherMax c.val i) :
    c.val (i + 1) = otherMax c.val i ∧ c.val (i + 2) = otherMax c.val i := by
  have h₁ := (c.property (i + 1)).2
  have h₂ := (c.property (i + 2)).2
  unfold otherMax at h₁ h₂ hlt ⊢
  rw [rotateOnce, rotateLeft] at h₁
  rw [rotateRight, rotateTwice] at h₂
  rcases le_total (c.val (i + 1)) (c.val (i + 2)) with h | h
  · rw [max_eq_right h] at hlt ⊢
    exact ⟨le_antisymm h (by
      rcases le_max_iff.mp h₂ with hlow | hhigh
      · exact (not_le_of_gt hlt hlow).elim
      · exact hhigh), rfl⟩
  · rw [max_eq_left h] at hlt ⊢
    exact ⟨rfl, le_antisymm h (by
      rcases le_max_iff.mp h₁ with hlow | hhigh
      · exact hlow
      · exact (not_le_of_gt hlt hhigh).elim)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro a b c hac
  funext i
  let m : Fin 3 → ℝ := fun k => min (a.val k) (b.val k)
  have min_max (k : Fin 3) :
      min (a.val k) (max (b.val k) (c.val k)) = max (m k) (c.val k) := by
    change a.val k ⊓ (b.val k ⊔ c.val k) = (a.val k ⊓ b.val k) ⊔ c.val k
    rw [inf_sup_left, inf_eq_right.mpr (hac k)]
  change min (min (a.val i) (max (b.val i) (c.val i)))
      (max (min (a.val (i + 1)) (max (b.val (i + 1)) (c.val (i + 1))))
        (min (a.val (i + 2)) (max (b.val (i + 2)) (c.val (i + 2))))) =
    max (min (m i) (otherMax m i)) (c.val i)
  rw [min_max, min_max, min_max]
  have regroup :
      max (max (m (i + 1)) (c.val (i + 1))) (max (m (i + 2)) (c.val (i + 2))) =
        max (otherMax m i) (otherMax c.val i) := by
    unfold otherMax
    ac_rfl
  rw [regroup]
  have hc := (c.property i).2
  apply le_antisymm
  · have extra : min (m i) (otherMax c.val i) ≤
        max (min (m i) (otherMax m i)) (c.val i) := by
      rcases eq_or_lt_of_le hc with heq | hlt
      · rw [← heq]
        exact le_trans (min_le_right _ _) (le_max_right _ _)
      · have ⟨h₁, h₂⟩ := otherCoordinatesTie c i hlt
        have hm : min (otherMax c.val i) (otherMax b.val i) ≤ otherMax m i := by
          unfold otherMax at ⊢
          change otherMax c.val i ⊓ (b.val (i + 1) ⊔ b.val (i + 2)) ≤
            (a.val (i + 1) ⊓ b.val (i + 1)) ⊔ (a.val (i + 2) ⊓ b.val (i + 2))
          rw [inf_sup_left]
          exact sup_le_sup (inf_le_inf_right _ (h₁ ▸ hac (i + 1)))
            (inf_le_inf_right _ (h₂ ▸ hac (i + 2)))
        have hcap : min (m i) (otherMax c.val i) ≤ otherMax m i := by
          apply le_trans _ hm
          exact le_min (min_le_right _ _)
            (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (b.property i).2))
        exact le_trans (le_min (min_le_left _ _) hcap) (le_max_left _ _)
    change (m i ⊔ c.val i) ⊓ (otherMax m i ⊔ otherMax c.val i) ≤
      (m i ⊓ otherMax m i) ⊔ c.val i
    rw [inf_comm (m i ⊔ c.val i), inf_sup_left]
    apply sup_le
    · rw [inf_comm, inf_sup_left]
      exact sup_le (le_sup_left) extra
    · exact le_trans inf_le_right le_sup_right
  · exact max_le
      (le_min (le_trans (min_le_left _ _) (le_max_left _ _))
        (le_trans (min_le_right _ _) (le_max_left _ _)))
      (le_min (le_max_right _ _) (le_trans hc (le_max_right _ _)))
