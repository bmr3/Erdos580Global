import Erdos580.ResidualPaths
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A dense set with a uniform internal degree bound remains connected after
deleting at most two percent of its vertices. -/
theorem robust_reserve (G : SimpleGraph V) (R U : Finset V)
    (hR : 0<R.card) (hU : 50*(U∩R).card≤R.card)
    (hmin : ∀ v∈R, 29*R.card≤100*cutDegree G R v)
    (hdens : 325*R.card*R.card≤1000*edgeCount (G.induce (R : Set V))) :
    let K := R\U
    (G.induce (K : Set V)).Connected ∧
      (∀ v∈K, 27*R.card≤100*cutDegree G K v) := by
  classical
  let K := R\U
  let Z := R∩U
  have hZ : Z.card=(U∩R).card := by rw [Finset.inter_comm]
  have hK : K.card+Z.card=R.card := Finset.card_sdiff_add_card_inter R U
  have hKsub : K⊆R := Finset.sdiff_subset
  have hKpos : 0<K.card := by omega
  have hKmin : ∀ v∈K, 27*R.card≤100*cutDegree G K v := by
    intro v hv
    have h := cutDegree_delete G R U v
    have hh := hmin v (hKsub hv)
    change cutDegree G R v≤cutDegree G K v+Z.card at h
    omega
  have hKdens : 305*R.card*R.card≤1000*edgeCount (G.induce (K : Set V)) := by
    have h := induced_edge_deletion_identity G R Z Finset.inter_subset_left
    have he : R\Z=K := by ext v; simp [Z,K]
    rw [he] at h
    have hs : (∑ v∈Z,cutDegree G R v)≤Z.card*R.card := by
      calc
        _ ≤ ∑ _∈Z,R.card := Finset.sum_le_sum (fun v hv => cutDegree_le_card G R v)
        _ = _ := by simp
    have hm := Nat.mul_le_mul_right R.card (show 50*Z.card≤R.card by omega)
    nlinarith only [h,hs,hm,hdens]
  refine ⟨?_,hKmin⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hKpos
  let root : (K : Set V) := ⟨v,hv⟩
  let g := G.induce (K : Set V)
  refine ⟨root,?_⟩
  intro y
  by_contra hy
  let A := K.filter (fun v => ∃ hv : v∈K, g.Reachable root ⟨v,hv⟩)
  let B := K\A
  have hAsub : A⊆K := Finset.filter_subset _ _
  have hBsub : B⊆K := Finset.sdiff_subset
  have hAv : v∈A := Finset.mem_filter.mpr ⟨hv,hv,SimpleGraph.Reachable.refl _⟩
  have hBy : y.val∈B := Finset.mem_sdiff.mpr ⟨y.property,fun h => hy ((Finset.mem_filter.mp h).2.choose_spec)⟩
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hAB : A∪B=K := by
    ext x
    simp only [B,Finset.mem_union,Finset.mem_sdiff]
    have h : x∈A → x∈K := fun hx => hAsub hx
    tauto
  have hcross : ∀ a∈A,∀ b∈B,¬G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨haK,haR⟩ := (Finset.mem_filter.mp ha).2
    have hbK := hBsub hb
    have he : g.Adj ⟨a,haK⟩ ⟨b,hbK⟩ := hab
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbK,hbK,haR.trans he.reachable⟩)
  have hzeroA : ∀ a∈A,cutDegree G B a=0 := by
    intro a ha
    rw [cutDegree_eq_sum]
    exact Finset.sum_eq_zero (fun b hb => by simp [hcross a ha b hb])
  have hzeroB : ∀ b∈B,cutDegree G A b=0 := by
    intro b hb
    rw [cutDegree_eq_sum]
    exact Finset.sum_eq_zero (fun a ha => by have hn : ¬G.Adj b a := fun h => hcross a ha b hb h.symm; simp [hn])
  have hda : ∀ a∈A,cutDegree G K a≤A.card := by
    intro a ha
    rw [←hAB,cutDegree_union_of_disjoint G A B hdis,hzeroA a ha,Nat.add_zero]
    exact cutDegree_le_card G A a
  have hdb : ∀ b∈B,cutDegree G K b≤B.card := by
    intro b hb
    rw [←hAB,cutDegree_union_of_disjoint G A B hdis,hzeroB b hb,Nat.zero_add]
    exact cutDegree_le_card G B b
  have hca : 27*R.card≤100*A.card := by have := hKmin v hv; have := hda v hAv; omega
  have hcb : 27*R.card≤100*B.card := by have := hKmin y.val y.property; have := hdb y.val hBy; omega
  have hsum : A.card+B.card≤R.card := by
    rw [←Finset.card_union_of_disjoint hdis,hAB]
    omega
  have htot : 2*edgeCount (G.induce (K : Set V))≤A.card*A.card+B.card*B.card := by
    rw [←internal_degree_sum G K,←hAB,Finset.sum_union hdis]
    -- Do not rewrite K in the summands.
    change (∑ a∈A,cutDegree G (A∪B) a)+(∑ b∈B,cutDegree G (A∪B) b)≤_
    rw [hAB]
    have ha : (∑ a∈A,cutDegree G K a)≤A.card*A.card := by
      simpa using Finset.sum_le_sum hda
    have hb : (∑ b∈B,cutDegree G K b)≤B.card*B.card := by
      simpa using Finset.sum_le_sum hdb
    omega
  -- Work over integers to avoid truncated subtraction.
  have ha : (27:ℤ)*R.card≤100*A.card := by exact_mod_cast hca
  have hb : (27:ℤ)*R.card≤100*B.card := by exact_mod_cast hcb
  have hab : (A.card:ℤ)+B.card≤R.card := by exact_mod_cast hsum
  have hr : (0:ℤ)<R.card := by exact_mod_cast hR
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have h2 := mul_nonneg (sub_nonneg.mpr hab) (show (0:ℤ)≤100*((R.card:ℤ)+A.card+B.card)-54*R.card by omega)
  have hd : (305:ℤ)*R.card*R.card≤1000*edgeCount (G.induce (K : Set V)) := by exact_mod_cast hKdens
  have ht : (2:ℤ)*edgeCount (G.induce (K : Set V))≤(A.card:ℤ)*A.card+(B.card:ℤ)*B.card := by exact_mod_cast htot
  nlinarith only [h1,h2,hd,ht,mul_pos hr hr]

/-- A shortest walk in a graph whose internal degree exceeds a quarter of
the ambient reservoir order has length at most eight. -/
theorem reserve_short_walk (G : SimpleGraph V) (R K : Finset V)
    (hR : 0<R.card) (hK : K⊆R)
    (hc : (G.induce (K : Set V)).Connected)
    (hmin : ∀ v∈K,27*R.card≤100*cutDegree G K v)
    (x y : (K : Set V)) :
    ∃ p : (G.induce (K : Set V)).Walk x y, p.IsPath ∧ p.length≤8 := by
  classical
  let g := G.induce (K : Set V)
  obtain ⟨p,hp,hlen⟩ := hc.exists_path_of_dist x y
  refine ⟨p,hp,?_⟩
  by_contra! hlong
  have hprefix : ∀ i≤p.length, g.dist x (p.getVert i)=i := by
    intro i hi
    have h1 := SimpleGraph.dist_le (p.take i)
    have h2 := SimpleGraph.dist_le (p.drop i)
    rw [SimpleGraph.Walk.take_length,min_eq_left hi] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    have ht := hc.dist_triangle (u:=x) (v:=p.getVert i) (w:=y)
    change g.dist x y ≤ g.dist x (p.getVert i)+g.dist (p.getVert i) y at ht
    change g.dist x (p.getVert i) ≤ i at h1
    change g.dist (p.getVert i) y ≤ p.length-i at h2
    change p.length = g.dist x y at hlen
    omega
  let N := fun i : Fin 4 => neighbors G (p.getVert (3*i.val)).val ∩ K
  have hdis : ∀ i∈(univ : Finset (Fin 4)), ∀ j∈(univ : Finset (Fin 4)), i≠j → Disjoint (N i) (N j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hzi : z∈K := (Finset.mem_inter.mp hz).2
    let z' : (K : Set V) := ⟨z,hzi⟩
    have ha : g.Adj (p.getVert (3*i.val)) z' :=
      (mem_neighbors_iff G _ _).mp (Finset.mem_inter.mp hz).1
    have hb : g.Adj (p.getVert (3*j.val)) z' :=
      (mem_neighbors_iff G _ _).mp (Finset.mem_inter.mp hz').1
    have hdist : g.dist (p.getVert (3*i.val)) (p.getVert (3*j.val))≤2 := by
      have hw := SimpleGraph.dist_le (ha.toWalk.append hb.symm.toWalk)
      simpa using hw
    have hdist' : g.dist (p.getVert (3*j.val)) (p.getVert (3*i.val))≤2 := by
      have hw := SimpleGraph.dist_le (hb.toWalk.append ha.symm.toWalk)
      simpa using hw
    have hti := hc.dist_triangle (u:=x) (v:=p.getVert (3*j.val)) (w:=p.getVert (3*i.val))
    have htj := hc.dist_triangle (u:=x) (v:=p.getVert (3*i.val)) (w:=p.getVert (3*j.val))
    change g.dist x (p.getVert (3*i.val)) ≤ g.dist x (p.getVert (3*j.val))+g.dist (p.getVert (3*j.val)) (p.getVert (3*i.val)) at hti
    change g.dist x (p.getVert (3*j.val)) ≤ g.dist x (p.getVert (3*i.val))+g.dist (p.getVert (3*i.val)) (p.getVert (3*j.val)) at htj
    rw [hprefix _ (by omega),hprefix _ (by omega)] at hti htj
    have hne : i.val≠j.val := fun h => hij (Fin.ext h)
    omega
  have hsum : (∑ i : Fin 4,(N i).card)≤R.card := by
    rw [←Finset.card_biUnion (fun i hi j hj hij => hdis i hi j hj hij)]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨i,hi,hv'⟩ := Finset.mem_biUnion.mp hv
    exact hK (Finset.mem_inter.mp hv').2
  have hNmin : ∀ i : Fin 4,27*R.card≤100*(N i).card := by
    intro i
    exact hmin _ (p.getVert (3*i.val)).property
  have hs := Finset.sum_le_sum (s:=(univ : Finset (Fin 4))) (fun i _ => hNmin i)
  have hs' : 108*R.card ≤ 100*(∑ i : Fin 4,(N i).card) := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    norm_num at hs
    omega
  omega

#print axioms robust_reserve
#print axioms reserve_short_walk
end Erdos580
