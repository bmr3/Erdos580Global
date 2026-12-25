import Erdos580.StrictCore
namespace Erdos580
open Finset

/-- The exact leaf-sensitive threshold, without Woodall or probability. -/
theorem median_tree_even_leaf_sensitive (k m : Nat) (hk : 0 < k) (hm : 1 ≤ m)
    (hmk : m ≤ k)
    (G : SimpleGraph (Fin (2*k))) (hG : k ≤ (high G k).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hsize : 3*m ≤ 2*k+(m-(internalSet T).card)+5) : Contains G T := by
  classical
  by_cases hs : m < 3
  · exact median_tree_even_two_thirds k m hk hm hmk (by omega) G hG T hT
  by_contra hf
  obtain ⟨H,hHG,hfree,hcard,hdegrees,hind⟩ := normalize_counterexample G k m hk hmk T hG hf
  have hb := normalized_core_bounds k m hk (by omega) hmk H T hT (high H k) hcard hdegrees
    (fun x hx y hy => hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)) hfree
  dsimp at hb
  omega

/-- Literal all-order leaf-sensitive result in the user's vertex formulation. -/
theorem median_tree_all_orders_leaf_sensitive (n m : Nat) (hm : 1 ≤ m)
    (hmk : m ≤ n/2)
    (G : SimpleGraph (Fin n)) (hG : (n+1)/2 ≤ (high G ((n+1)/2)).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hsize : 3*m ≤ 2*(n/2)+(m-(internalSet T).card)+5) : Contains G T := by
  generalize hkdef : n/2 = k at *
  have hk : 0 < k := by omega
  have hn : n=2*k ∨ n=2*k+1 := by omega
  rcases hn with hn | hn
  · subst n
    exact median_tree_even_leaf_sensitive k m hk hm hmk G
      (by simpa only [show (2*k+1)/2=k by omega] using hG) T hT hsize
  · subst n
    let H : SimpleGraph (Fin (2*k)) := G.comap Fin.castSucc
    have hhigh : k+1 ≤ (high G (k+1)).card := by
      simpa only [show (2*k+1+1)/2=k+1 by omega] using hG
    have hdel := high_delete_last (k := k) G
    have hH : k ≤ (high H k).card := by
      change k ≤ (high (G.comap Fin.castSucc) k).card
      omega
    obtain ⟨f,hf,ha⟩ := median_tree_even_leaf_sensitive k m hk hm hmk H hH T hT hsize
    exact ⟨Fin.castSucc ∘ f,(Fin.castSucc_injective _).comp hf,fun _ _ h => ha h⟩

/-- In particular, the explicit strict coefficient is kernel-certified
for k < 4,000,000, or, for every k, the complementary leaf-rich regime. -/
theorem strict_bound_leaf_or_small (n m : Nat) (hm : 1 ≤ m)
    (hmk : m ≤ n/2) (hsize : 1500000*m ≤ 1000001*(n/2))
    (G : SimpleGraph (Fin n)) (hG : (n+1)/2 ≤ (high G ((n+1)/2)).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (hleaf : 500000*(m-(internalSet T).card+6) > n/2 ∨ n/2 < 4000000) :
    Contains G T := by
  classical
  by_cases hsmall : m < 3
  · exact median_tree_all_orders_two_thirds n m hm hmk (by omega) G hG T hT
  apply median_tree_all_orders_leaf_sensitive n m hm hmk G hG T hT
  have hA := (internalSet_leafCore T hT (by simpa using (show 3 ≤ m by omega))).2.2.2
  simp only [Fintype.card_fin] at hA
  omega

#print axioms median_tree_all_orders_leaf_sensitive
#print axioms strict_bound_leaf_or_small
end Erdos580
