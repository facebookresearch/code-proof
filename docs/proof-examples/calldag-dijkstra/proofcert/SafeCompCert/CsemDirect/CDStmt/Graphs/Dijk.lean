import SafeCompCert.Testing.CDDijkstraCsemSpec

namespace SafeCompCert.CDStmt.Graphs

open SafeCompCert.Testing.CDGraph SafeCompCert.Testing.CDGraph2
open SafeCompCert.Testing.CDDijkstraInv

def dijG : WCSR := ⟨⟨5, 6, [0, 2, 3, 5, 6, 6], [1, 2, 3, 1, 3, 0]⟩, [4, 1, 1, 2, 5, 3]⟩

theorem dijG_edge_cases {u v w : Int} (h : dijG.WEdge u v w) :
    (u = 0 ∧ v = 1 ∧ w = 4) ∨ (u = 0 ∧ v = 2 ∧ w = 1) ∨ (u = 1 ∧ v = 3 ∧ w = 1) ∨
      (u = 2 ∧ v = 1 ∧ w = 2) ∨ (u = 2 ∧ v = 3 ∧ w = 5) ∨ (u = 3 ∧ v = 0 ∧ w = 3) := by
  obtain ⟨hu0, hu5, e, he1, he2, hd, hw⟩ := h
  have hn : (dijG.n : Int) = 5 := rfl
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · have h1 : cell dijG.off 0 = 0 := rfl
    have h2 : cell dijG.off (0 + 1) = 2 := rfl
    rw [h1] at he1; rw [h2] at he2
    have he : e = 0 ∨ e = 1 := by omega
    rcases he with rfl | rfl
    · have hd0 : cell dijG.dst 0 = 1 := rfl
      have hw0 : cell dijG.wt 0 = 4 := rfl
      rw [hd0] at hd; rw [hw0] at hw; exact .inl ⟨rfl, hd.symm, hw.symm⟩
    · have hd0 : cell dijG.dst 1 = 2 := rfl
      have hw0 : cell dijG.wt 1 = 1 := rfl
      rw [hd0] at hd; rw [hw0] at hw; exact .inr (.inl ⟨rfl, hd.symm, hw.symm⟩)
  · have h1 : cell dijG.off 1 = 2 := rfl
    have h2 : cell dijG.off (1 + 1) = 3 := rfl
    rw [h1] at he1; rw [h2] at he2
    have he : e = 2 := by omega
    subst he
    have hd0 : cell dijG.dst 2 = 3 := rfl
    have hw0 : cell dijG.wt 2 = 1 := rfl
    rw [hd0] at hd; rw [hw0] at hw; exact .inr (.inr (.inl ⟨rfl, hd.symm, hw.symm⟩))
  · have h1 : cell dijG.off 2 = 3 := rfl
    have h2 : cell dijG.off (2 + 1) = 5 := rfl
    rw [h1] at he1; rw [h2] at he2
    have he : e = 3 ∨ e = 4 := by omega
    rcases he with rfl | rfl
    · have hd0 : cell dijG.dst 3 = 1 := rfl
      have hw0 : cell dijG.wt 3 = 2 := rfl
      rw [hd0] at hd; rw [hw0] at hw; exact .inr (.inr (.inr (.inl ⟨rfl, hd.symm, hw.symm⟩)))
    · have hd0 : cell dijG.dst 4 = 3 := rfl
      have hw0 : cell dijG.wt 4 = 5 := rfl
      rw [hd0] at hd; rw [hw0] at hw; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hd.symm, hw.symm⟩))))
  · have h1 : cell dijG.off 3 = 5 := rfl
    have h2 : cell dijG.off (3 + 1) = 6 := rfl
    rw [h1] at he1; rw [h2] at he2
    have he : e = 5 := by omega
    subst he
    have hd0 : cell dijG.dst 5 = 0 := rfl
    have hw0 : cell dijG.wt 5 = 3 := rfl
    rw [hd0] at hd; rw [hw0] at hw; exact .inr (.inr (.inr (.inr (.inr ⟨rfl, hd.symm, hw.symm⟩))))
  · have h1 : cell dijG.off 4 = 6 := rfl
    have h2 : cell dijG.off (4 + 1) = 6 := rfl
    rw [h1] at he1; rw [h2] at he2; omega

theorem dijG_edge_0_2 : dijG.WEdge 0 2 1 :=
  ⟨by decide, by decide, 1, by decide, by decide, rfl, rfl⟩

theorem dijG_edge_2_1 : dijG.WEdge 2 1 2 :=
  ⟨by decide, by decide, 3, by decide, by decide, rfl, rfl⟩

theorem dijG_edge_1_3 : dijG.WEdge 1 3 1 :=
  ⟨by decide, by decide, 2, by decide, by decide, rfl, rfl⟩

theorem dijG_walk_2 : Walk dijG 0 2 1 := .cons .nil dijG_edge_0_2

theorem dijG_walk_1 : Walk dijG 0 1 3 := .cons dijG_walk_2 dijG_edge_2_1

theorem dijG_walk_3 : Walk dijG 0 3 4 := .cons dijG_walk_1 dijG_edge_1_3

theorem dijG_noOverflow : SafeCompCert.Testing.CDDijkstraInv.NoOverflow dijG 0 := by
  intro u v w d _hw hmin he
  rcases dijG_edge_cases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hd := hmin 0 .nil; omega
  · have hd := hmin 0 .nil; omega
  · have hd := hmin 3 dijG_walk_1; omega
  · have hd := hmin 1 dijG_walk_2; omega
  · have hd := hmin 1 dijG_walk_2; omega
  · have hd := hmin 4 dijG_walk_3; omega

end SafeCompCert.CDStmt.Graphs
