import FirstVisit
import W854AcceptedSlope18

namespace W854.FirstVisit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exact18 : Exact W854.SingleRank18.ranks18 :=
  ⟨W854.SingleRank18.rank1, W854.SingleRank18.rank2, W854.SingleRank18.rank3, W854.SingleRank18.rank4, W854.SingleRank18.rank5,
    W854.SingleRank18.rank6, W854.SingleRank18.rank7, W854.SingleRank18.rank8, W854.SingleRank18.rank9, W854.SingleRank18.rank10,
    W854.SingleRank18.rank11, W854.SingleRank18.rank12, W854.SingleRank18.rank13, W854.SingleRank18.rank14, W854.SingleRank18.rank15,
    W854.SingleRank18.rank16, W854.SingleRank18.rank17, W854.SingleRank18.rank18, W854.SingleRank18.rank19, W854.SingleRank18.rank20,
    W854.SingleRank18.rank21, W854.SingleRank18.rank22, W854.SingleRank18.rank23, W854.SingleRank18.rank24, W854.SingleRank18.rank25,
    W854.SingleRank18.rank26, W854.SingleRank18.rank27, W854.SingleRank18.rank28, W854.SingleRank18.rank29, W854.SingleRank18.rank30,
    W854.SingleRank18.rank31, W854.SingleRank18.rank32, W854.SingleRank18.rank33, W854.SingleRank18.rank34, W854.SingleRank18.rank35,
    W854.SingleRank18.rank36, W854.SingleRank18.rank37, W854.SingleRank18.rank38, W854.SingleRank18.rank39, W854.SingleRank18.rank40,
    W854.SingleRank18.rank41, W854.SingleRank18.rank42, W854.SingleRank18.rank43, W854.SingleRank18.rank44, W854.SingleRank18.rank45,
    W854.SingleRank18.rank46, W854.SingleRank18.rank47, W854.SingleRank18.rank48, W854.SingleRank18.rank49, W854.SingleRank18.rank50,
    W854.SingleRank18.rank51, W854.SingleRank18.rank52, W854.SingleRank18.rank53, W854.SingleRank18.rank54, W854.SingleRank18.rank55,
    W854.SingleRank18.rank56, W854.SingleRank18.rank57, W854.SingleRank18.rank58, W854.SingleRank18.rank59, W854.SingleRank18.rank60,
    W854.SingleRank18.rank61, W854.SingleRank18.rank62, W854.SingleRank18.rank63, W854.SingleRank18.rank64, W854.SingleRank18.rank65,
    W854.SingleRank18.rank66, W854.SingleRank18.rank67, W854.SingleRank18.rank68, W854.SingleRank18.rank69, W854.SingleRank18.rank70,
    W854.SingleRank18.rank71, W854.SingleRank18.rank72, W854.SingleRank18.rank73, W854.SingleRank18.rank74, W854.SingleRank18.rank75,
    W854.SingleRank18.rank76, W854.SingleRank18.rank77, W854.SingleRank18.rank78, W854.SingleRank18.rank79, W854.SingleRank18.rank80,
    W854.SingleRank18.rank81, W854.SingleRank18.rank82, W854.SingleRank18.rank83, W854.SingleRank18.rank84, W854.SingleRank18.rank85,
    W854.SingleRank18.rank86, W854.SingleRank18.rank87, W854.SingleRank18.rank88, W854.SingleRank18.rank89, W854.SingleRank18.rank90,
    W854.SingleRank18.rank91, W854.SingleRank18.rank92, W854.SingleRank18.rank93, W854.SingleRank18.rank94, W854.SingleRank18.rank95,
    W854.SingleRank18.rank96, W854.SingleRank18.rank97, W854.SingleRank18.rank98, W854.SingleRank18.rank99, W854.SingleRank18.rank100,
    W854.SingleRank18.rank101, W854.SingleRank18.rank102, W854.SingleRank18.rank103, W854.SingleRank18.rank104, W854.SingleRank18.rank105,
    W854.SingleRank18.rank106, W854.SingleRank18.rank107, W854.SingleRank18.rank108, W854.SingleRank18.rank109, W854.SingleRank18.rank110,
    W854.SingleRank18.rank111, W854.SingleRank18.rank112, W854.SingleRank18.rank113, W854.SingleRank18.rank114, W854.SingleRank18.rank115,
    W854.SingleRank18.rank116, W854.SingleRank18.rank117, W854.SingleRank18.rank118, W854.SingleRank18.rank119, W854.SingleRank18.rank120,
    W854.SingleRank18.rank121, W854.SingleRank18.rank122, W854.SingleRank18.rank123, W854.SingleRank18.rank124, W854.SingleRank18.rank125,
    W854.SingleRank18.rank126, W854.SingleRank18.rank127, W854.SingleRank18.rank128, W854.SingleRank18.rank129, W854.SingleRank18.rank130,
    W854.SingleRank18.rank131, W854.SingleRank18.rank132, W854.SingleRank18.rank133, W854.SingleRank18.rank134, W854.SingleRank18.rank135,
    W854.SingleRank18.rank136, W854.SingleRank18.rank137, W854.SingleRank18.rank138, W854.SingleRank18.rank139, W854.SingleRank18.rank140,
    W854.SingleRank18.rank141, W854.SingleRank18.rank142, W854.SingleRank18.rank143, W854.SingleRank18.rank144, W854.SingleRank18.rank145,
    W854.SingleRank18.rank146, W854.SingleRank18.rank147, W854.SingleRank18.rank148, W854.SingleRank18.rank149, W854.SingleRank18.rank150,
    W854.SingleRank18.rank151, W854.SingleRank18.rank152, W854.SingleRank18.rank153, W854.SingleRank18.rank154, W854.SingleRank18.rank155,
    W854.SingleRank18.rank156, W854.SingleRank18.rank157, W854.SingleRank18.rank158, W854.SingleRank18.rank159, W854.SingleRank18.rank160,
    W854.SingleRank18.rank161, W854.SingleRank18.rank162, W854.SingleRank18.rank163, W854.SingleRank18.rank164, W854.SingleRank18.rank165,
    W854.SingleRank18.rank166, W854.SingleRank18.rank167, W854.SingleRank18.rank168, W854.SingleRank18.rank169, W854.SingleRank18.rank170,
    W854.SingleRank18.rank171, W854.SingleRank18.rank172, W854.SingleRank18.rank173, W854.SingleRank18.rank174, W854.SingleRank18.rank175,
    W854.SingleRank18.rank176, W854.SingleRank18.rank177, W854.SingleRank18.rank178, W854.SingleRank18.rank179, W854.SingleRank18.rank180,
    W854.SingleRank18.rank181, W854.SingleRank18.rank182, W854.SingleRank18.rank183, W854.SingleRank18.rank184, W854.SingleRank18.rank185,
    W854.SingleRank18.rank186, W854.SingleRank18.rank187, W854.SingleRank18.rank188, W854.SingleRank18.rank189, W854.SingleRank18.rank190,
    W854.SingleRank18.rank191, W854.SingleRank18.rank192, W854.SingleRank18.rank193, W854.SingleRank18.rank194, W854.SingleRank18.rank195,
    W854.SingleRank18.rank196, W854.SingleRank18.rank197, W854.SingleRank18.rank198, W854.SingleRank18.rank199, W854.SingleRank18.rank200,
    W854.SingleRank18.rank201, W854.SingleRank18.rank202, W854.SingleRank18.rank203, W854.SingleRank18.rank204, W854.SingleRank18.rank205,
    W854.SingleRank18.rank206, W854.SingleRank18.rank207, W854.SingleRank18.rank208, W854.SingleRank18.rank209, W854.SingleRank18.rank210,
    W854.SingleRank18.rank211, W854.SingleRank18.rank212, W854.SingleRank18.rank213, W854.SingleRank18.rank214, W854.SingleRank18.rank215,
    W854.SingleRank18.rank216, W854.SingleRank18.rank217, W854.SingleRank18.rank218, W854.SingleRank18.rank219, W854.SingleRank18.rank220,
    W854.SingleRank18.rank221, W854.SingleRank18.rank222, W854.SingleRank18.rank223, W854.SingleRank18.rank224, W854.SingleRank18.rank225,
    W854.SingleRank18.rank226, W854.SingleRank18.rank227, W854.SingleRank18.rank228, W854.SingleRank18.rank229, W854.SingleRank18.rank230,
    W854.SingleRank18.rank231, W854.SingleRank18.rank232, W854.SingleRank18.rank233, W854.SingleRank18.rank234, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first18 : IsLeast {j : ℕ | (W854.ExactTerminal.step 18)^[j] 1 = 13035617} 234 :=
  first (k := 18) (a := 1) exact18 (by decide +kernel)

#print axioms W854.FirstVisit.first18

end W854.FirstVisit
