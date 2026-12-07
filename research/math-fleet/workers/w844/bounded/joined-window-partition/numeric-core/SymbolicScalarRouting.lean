module
public import ScalarRows

@[expose] public section
namespace W844MiddleSlice4_1.ScalarRows
open ScalarBlockChain W844Large4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rowTotals (S A : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : Int)
    (h0 : Gate S A 0 v0)
    (h1 : Gate S A 1 v1)
    (h2 : Gate S A 2 v2)
    (h3 : Gate S A 3 v3)
    (h4 : Gate S A 4 v4)
    (h5 : Gate S A 5 v5)
    (h6 : Gate S A 6 v6)
    (h7 : Gate S A 7 v7)
    (h8 : Gate S A 8 v8)
    (h9 : Gate S A 9 v9)
    (h10 : Gate S A 10 v10)
    (h11 : Gate S A 11 v11)
    (h12 : Gate S A 12 v12)
    (h13 : Gate S A 13 v13)
    (h14 : Gate S A 14 v14) : raw S A = v0 + (v1 + (v2 + (v3 + (v4 + (v5 + (v6 + (v7 + (v8 + (v9 + (v10 + (v11 + (v12 + (v13 + (v14 + (0))))))))))))))) := by
  exact collect 30110134441897 31110 A S PLm NLm (origin S) [(p0,v0),(p1,v1),(p2,v2),(p3,v3),(p4,v4),(p5,v5),(p6,v6),(p7,v7),(p8,v8),(p9,v9),(p10,v10),(p11,v11),(p12,v12),(p13,v13),(p14,v14)] ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, trivial⟩
end W844MiddleSlice4_1.ScalarRows
#print axioms W844MiddleSlice4_1.ScalarRows.rowTotals
