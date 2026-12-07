import FirstVisit
import W854AcceptedSlope19

namespace W854.FirstVisit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exact19 : Exact W854.LastRank19.ranks19 :=
  ⟨W854.LastRank19.rank1, W854.LastRank19.rank2, W854.LastRank19.rank3, W854.LastRank19.rank4, W854.LastRank19.rank5,
    W854.LastRank19.rank6, W854.LastRank19.rank7, W854.LastRank19.rank8, W854.LastRank19.rank9, W854.LastRank19.rank10,
    W854.LastRank19.rank11, W854.LastRank19.rank12, W854.LastRank19.rank13, W854.LastRank19.rank14, W854.LastRank19.rank15,
    W854.LastRank19.rank16, W854.LastRank19.rank17, W854.LastRank19.rank18, W854.LastRank19.rank19, W854.LastRank19.rank20,
    W854.LastRank19.rank21, W854.LastRank19.rank22, W854.LastRank19.rank23, W854.LastRank19.rank24, W854.LastRank19.rank25,
    W854.LastRank19.rank26, W854.LastRank19.rank27, W854.LastRank19.rank28, W854.LastRank19.rank29, W854.LastRank19.rank30,
    W854.LastRank19.rank31, W854.LastRank19.rank32, W854.LastRank19.rank33, W854.LastRank19.rank34, W854.LastRank19.rank35,
    W854.LastRank19.rank36, W854.LastRank19.rank37, W854.LastRank19.rank38, W854.LastRank19.rank39, W854.LastRank19.rank40,
    W854.LastRank19.rank41, W854.LastRank19.rank42, W854.LastRank19.rank43, W854.LastRank19.rank44, W854.LastRank19.rank45,
    W854.LastRank19.rank46, W854.LastRank19.rank47, W854.LastRank19.rank48, W854.LastRank19.rank49, W854.LastRank19.rank50,
    W854.LastRank19.rank51, W854.LastRank19.rank52, W854.LastRank19.rank53, W854.LastRank19.rank54, W854.LastRank19.rank55,
    W854.LastRank19.rank56, W854.LastRank19.rank57, W854.LastRank19.rank58, W854.LastRank19.rank59, W854.LastRank19.rank60,
    W854.LastRank19.rank61, W854.LastRank19.rank62, W854.LastRank19.rank63, W854.LastRank19.rank64, W854.LastRank19.rank65,
    W854.LastRank19.rank66, W854.LastRank19.rank67, W854.LastRank19.rank68, W854.LastRank19.rank69, W854.LastRank19.rank70,
    W854.LastRank19.rank71, W854.LastRank19.rank72, W854.LastRank19.rank73, W854.LastRank19.rank74, W854.LastRank19.rank75,
    W854.LastRank19.rank76, W854.LastRank19.rank77, W854.LastRank19.rank78, W854.LastRank19.rank79, W854.LastRank19.rank80,
    W854.LastRank19.rank81, W854.LastRank19.rank82, W854.LastRank19.rank83, W854.LastRank19.rank84, W854.LastRank19.rank85,
    W854.LastRank19.rank86, W854.LastRank19.rank87, W854.LastRank19.rank88, W854.LastRank19.rank89, W854.LastRank19.rank90,
    W854.LastRank19.rank91, W854.LastRank19.rank92, W854.LastRank19.rank93, W854.LastRank19.rank94, W854.LastRank19.rank95,
    W854.LastRank19.rank96, W854.LastRank19.rank97, W854.LastRank19.rank98, W854.LastRank19.rank99, W854.LastRank19.rank100,
    W854.LastRank19.rank101, W854.LastRank19.rank102, W854.LastRank19.rank103, W854.LastRank19.rank104, W854.LastRank19.rank105,
    W854.LastRank19.rank106, W854.LastRank19.rank107, W854.LastRank19.rank108, W854.LastRank19.rank109, W854.LastRank19.rank110,
    W854.LastRank19.rank111, W854.LastRank19.rank112, W854.LastRank19.rank113, W854.LastRank19.rank114, W854.LastRank19.rank115,
    W854.LastRank19.rank116, W854.LastRank19.rank117, W854.LastRank19.rank118, W854.LastRank19.rank119, W854.LastRank19.rank120,
    W854.LastRank19.rank121, W854.LastRank19.rank122, W854.LastRank19.rank123, W854.LastRank19.rank124, W854.LastRank19.rank125,
    W854.LastRank19.rank126, W854.LastRank19.rank127, W854.LastRank19.rank128, W854.LastRank19.rank129, W854.LastRank19.rank130,
    W854.LastRank19.rank131, W854.LastRank19.rank132, W854.LastRank19.rank133, W854.LastRank19.rank134, W854.LastRank19.rank135,
    W854.LastRank19.rank136, W854.LastRank19.rank137, W854.LastRank19.rank138, W854.LastRank19.rank139, W854.LastRank19.rank140,
    W854.LastRank19.rank141, W854.LastRank19.rank142, W854.LastRank19.rank143, W854.LastRank19.rank144, W854.LastRank19.rank145,
    W854.LastRank19.rank146, W854.LastRank19.rank147, W854.LastRank19.rank148, W854.LastRank19.rank149, W854.LastRank19.rank150,
    W854.LastRank19.rank151, W854.LastRank19.rank152, W854.LastRank19.rank153, W854.LastRank19.rank154, W854.LastRank19.rank155,
    W854.LastRank19.rank156, W854.LastRank19.rank157, W854.LastRank19.rank158, W854.LastRank19.rank159, W854.LastRank19.rank160,
    W854.LastRank19.rank161, W854.LastRank19.rank162, W854.LastRank19.rank163, W854.LastRank19.rank164, W854.LastRank19.rank165,
    W854.LastRank19.rank166, W854.LastRank19.rank167, W854.LastRank19.rank168, W854.LastRank19.rank169, W854.LastRank19.rank170,
    W854.LastRank19.rank171, W854.LastRank19.rank172, W854.LastRank19.rank173, W854.LastRank19.rank174, W854.LastRank19.rank175,
    W854.LastRank19.rank176, W854.LastRank19.rank177, W854.LastRank19.rank178, W854.LastRank19.rank179, W854.LastRank19.rank180,
    W854.LastRank19.rank181, W854.LastRank19.rank182, W854.LastRank19.rank183, W854.LastRank19.rank184, W854.LastRank19.rank185,
    W854.LastRank19.rank186, W854.LastRank19.rank187, W854.LastRank19.rank188, W854.LastRank19.rank189, W854.LastRank19.rank190,
    W854.LastRank19.rank191, W854.LastRank19.rank192, W854.LastRank19.rank193, W854.LastRank19.rank194, W854.LastRank19.rank195,
    W854.LastRank19.rank196, W854.LastRank19.rank197, W854.LastRank19.rank198, W854.LastRank19.rank199, W854.LastRank19.rank200,
    W854.LastRank19.rank201, W854.LastRank19.rank202, W854.LastRank19.rank203, W854.LastRank19.rank204, W854.LastRank19.rank205,
    W854.LastRank19.rank206, W854.LastRank19.rank207, W854.LastRank19.rank208, W854.LastRank19.rank209, W854.LastRank19.rank210,
    W854.LastRank19.rank211, W854.LastRank19.rank212, W854.LastRank19.rank213, W854.LastRank19.rank214, W854.LastRank19.rank215,
    W854.LastRank19.rank216, W854.LastRank19.rank217, W854.LastRank19.rank218, W854.LastRank19.rank219, W854.LastRank19.rank220,
    W854.LastRank19.rank221, W854.LastRank19.rank222, W854.LastRank19.rank223, W854.LastRank19.rank224, W854.LastRank19.rank225,
    W854.LastRank19.rank226, W854.LastRank19.rank227, W854.LastRank19.rank228, W854.LastRank19.rank229, W854.LastRank19.rank230,
    W854.LastRank19.rank231, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first19 : IsLeast {j : ℕ | (W854.ExactTerminal.step 19)^[j] 1 = 30841311} 231 :=
  first (k := 19) (a := 1) exact19 (by decide +kernel)

#print axioms W854.FirstVisit.first19

theorem higher_slope_milestone {k : ℕ} (hk : 19 ≤ k) :
    30841311 ≤ (W854.ExactTerminal.step k)^[231] 1 := by
  have reached : (W854.ExactTerminal.step 19)^[231] 1 = 30841311 := first19.1
  rw [← reached]
  exact compare_iterations hk 231 1

#print axioms W854.FirstVisit.higher_slope_milestone

end W854.FirstVisit
