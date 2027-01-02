import Target
import SparseCube.Common
import SparseCube.Certificate

theorem wishpool_solution : wishpool_target_prop := by
  have hall : ∀ x, x ≤ 100000001 → martinezCube x → x ∈ SparseCube.roots := fun _ hx hc =>
    SparseCube.inc_complete_roots SparseCube.all_large SparseCube.small_checked hx hc
  have h₁ : SparseCube.goodList 100000001 = martinezPublished := by decide +kernel
  have h₂ : SparseCube.goodList 1000000 = martinezPublished.take 26 := by decide +kernel
  have h₃ : SparseCube.goodList 1000001 = martinezPublished.take 27 := by decide +kernel
  exact ⟨(SparseCube.prefix_eq_goodList hall).trans h₁,
    (SparseCube.prefix_eq_goodList (fun x hx => hall x (by omega))).trans h₂,
    (SparseCube.prefix_eq_goodList (fun x hx => hall x (by omega))).trans h₃⟩
