import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert846 : Certificate := .cut 5507 (.bands [(5098,5507,138)]) (.residue 31 [.bands [(5519,6011,160),(6022,6257,78),(6268,7772,482),(7786,10817,961),(10828,11597,245)],.bands [(5518,7159,522),(7171,7187,8),(7198,8552,433),(8563,10133,500),(10144,10442,97),(10453,11597,367)],.bands [(5518,5854,113),(5867,8083,701),(8098,8336,79),(8347,10694,752),(10706,11597,282)],.bands [(5518,6752,397),(6763,8027,401),(8038,9917,598),(9928,10568,206),(10579,11593,323)],.bands [(5518,6416,290),(6427,6602,58),(6613,9392,881),(9403,10511,355),(10522,11597,342)],.bands [(5518,5672,52),(5683,9017,1057),(9028,11597,817)],.bands [(5518,5987,153),(5998,7226,391),(7237,8432,382),(8443,9332,284),(9343,10382,332),(10393,11597,384)],.bands [(5518,5612,34),(5623,8402,882),(8413,9887,469),(9899,11597,541)],.bands [(5518,6199,221),(6211,9769,1128),(9781,10574,254),(10586,11597,325)],.bands [(5518,9707,1332),(9718,10819,352),(10831,11134,96),(11147,11597,147)],.bands [(5518,6451,299),(6463,7162,223),(7174,7262,30),(7274,8588,417),(8599,11597,954)],.bands [(5518,8252,868),(8263,8746,158),(8758,8993,77),(9004,10697,544),(10708,11072,115),(11083,11597,167)],.bands [(5518,8597,977),(8608,9371,245),(9382,11597,705)],.bands [(5518,5528,6),(5539,7946,764),(7957,10706,874),(10718,11201,156),(11213,11597,125)],.bands [(5518,6767,403),(6779,7229,142),(7243,7508,87),(7519,8194,216),(8207,8656,146),(8669,11327,847),(11338,11597,86)],.bands [(5518,5648,46),(5659,5989,109),(6001,6179,60),(6191,7109,294),(7121,8132,322),(8143,9092,302),(9103,9248,48),(9259,11387,679),(11398,11597,67)],.bands [(5518,6242,235),(6254,6704,147),(6716,6829,38),(6841,7666,261),(7681,9497,583),(9508,10646,364),(10657,11597,299)],.bands [(5518,5779,87),(5791,6521,235),(6532,8912,757),(8924,9221,94),(9232,10862,524),(10873,11597,232)],.bands [(5518,7298,567),(7309,7607,99),(7619,9557,618),(9571,11138,497),(11149,11597,145)],.bands [(5518,6806,415),(6817,10337,1117),(10349,10799,150),(10811,11597,247)],.bands [(5518,7264,555),(7276,9374,667),(9388,11597,706)],.bands [(5518,5531,7),(5542,9811,1355),(9824,11597,563)],.bands [(5518,5627,40),(5638,7114,472),(7127,7922,253),(7933,11204,1037),(11216,11597,125)],.bands [(5518,8081,817),(8093,8198,35),(8209,9874,536),(9887,10708,262),(10721,11597,279)],.bands [(5518,7396,596),(7408,11597,1330)],.bands [(5518,8483,940),(8494,8978,157),(8989,9224,76),(9236,11597,751)],.bands [(5518,5597,30),(5608,8174,812),(8188,8761,185),(8773,11057,728),(11068,11597,171)],.bands [(5518,6872,434),(6883,7894,324),(7906,8824,291),(8836,8914,31),(8926,9014,29),(9026,11306,730),(11318,11597,90)],.bands [(5518,6808,417),(6821,7496,214),(7507,7649,49),(7661,8236,182),(8248,8948,229),(8959,10378,451),(10391,10904,168),(10916,11597,218)],.bands [(5518,9602,1297),(9613,9881,88),(9896,11597,541)],.cut 6407 (.bands [(5518,6196,219),(6208,6407,70)]) (.cut 10966 (.residue 37 [.bands [(6421,6806,123),(6817,10133,1020),(10144,10966,257)],.bands [(6421,6767,109),(6779,10966,1291)],.bands [(6421,7396,300),(7409,8174,241),(8188,8432,80),(8443,8948,160),(8959,9874,287),(9887,10966,334)],.bands [(6421,8027,495),(8038,9248,372),(9259,10471,381),(10484,10502,8),(10513,10799,92),(10811,10966,50)],.bands [(6421,7247,253),(7258,7586,105),(7597,10693,960),(10706,10966,82)],.bands [(6421,7433,310),(7444,7508,23),(7519,8656,353),(8669,9769,342),(9781,10511,228),(10522,10966,142)],.bands [(6421,8252,565),(8263,10966,835)],.bands [(6421,8914,769),(8926,9917,309),(9928,10966,323)],.bands [(6421,9881,1064),(9896,10966,335)],.bands [(6421,6808,123),(6821,7922,338),(7933,8402,150),(8413,10966,789)],.bands [(6421,7109,216),(7121,8552,441),(8563,8993,135),(9004,10966,611)],.bands [(6421,7772,416),(7786,9221,442),(9232,9662,140),(9673,10966,397)],.bands [(6421,7262,257),(7274,9811,787),(9824,10966,356)],.bands [(6421,8588,667),(8599,8891,94),(8902,9332,134),(9343,9371,12),(9382,10474,344),(10487,10697,67),(10708,10966,81)],.bands [(6421,7226,249),(7237,7298,20),(7309,7666,115),(7681,10442,856),(10453,10963,161)],.bands [(6421,6521,31),(6532,6704,60),(6716,7187,143),(7198,8483,400),(8494,8597,33),(8608,10706,650),(10718,10817,35),(10828,10966,46)],.bands [(6421,8336,592),(8347,10966,812)],.bands [(6421,7114,217),(7127,8081,296),(8093,9887,557),(9899,10966,333)],.bands [(6421,8266,569),(8278,9077,248),(9088,9707,199),(9718,10189,146),(10201,10966,240)],.bands [(6421,6934,159),(6946,9224,702),(9236,10337,346),(10349,10966,194)],.bands [(6427,6451,10),(6463,7894,442),(7906,9557,516),(9571,10223,201),(10237,10966,230)],.bands [(6421,6599,56),(6613,7159,170),(7171,7712,171),(7723,8194,147),(8207,8746,169),(8758,9374,193),(9388,10966,493)],.bands [(6421,7229,251),(7243,7264,8),(7276,10378,963),(10391,10966,182)],.bands [(6421,7121,216),(7136,9452,713),(9463,10966,470)],.bands [(6421,10748,1333),(10762,10819,22),(10831,10966,45)],.bands [(6421,7496,331),(7507,8453,296),(8464,8824,111),(8836,9602,243),(9613,10708,338),(10721,10966,80)],.bands [(6421,9014,797),(9026,10862,572),(10873,10966,31)],.bands [(6421,6752,106),(6763,6938,56),(6949,8083,347),(8098,10966,893)],.bands [(6421,6829,128),(6841,7607,238),(7619,10966,1037)],.bands [(6421,8236,557),(8248,10568,719),(10579,10966,123)],.bands [(6421,7162,227),(7174,8198,321),(8209,8978,239),(8992,9497,162),(9508,9754,80),(9766,10646,271),(10657,10966,98)],.bands [(6421,7946,469),(7957,9574,502),(9586,10382,248),(10393,10904,162),(10916,10966,18)],.bands [(6421,7127,217),(7138,7649,161),(7661,10966,1023)],.bands [(6421,6872,141),(6883,8056,363),(8069,8423,113),(8438,9092,203),(9103,10966,579)],.bands [(6421,8132,527),(8143,8912,242),(8924,10574,511),(10586,10966,120)],.bands [(6421,9017,797),(9028,9539,164),(9551,10966,438)],.bands [(6421,7058,198),(7069,8761,519),(8773,9391,195),(9403,10966,488)]]) (.bands [(10979,11597,201)]))])
theorem bounded846 : Bounded primes 10 4423 domain846 :=
  sound (cert := cert846) (fuel := 6) (by decide +kernel)
#print axioms bounded846

private def cert847 : Certificate := .bands [(5098,5597,168),(5608,9602,1314),(9613,11597,648)]
theorem bounded847 : Bounded primes 10 4423 domain847 :=
  sound (cert := cert847) (fuel := 1) (by decide +kernel)
#print axioms bounded847

private def cert848 : Certificate := .bands [(5098,6451,450),(6463,6521,21),(6532,7508,322),(7519,8132,203),(8143,8588,149),(8599,10133,507),(10144,10382,82),(10393,11597,397)]
theorem bounded848 : Bounded primes 10 4423 domain848 :=
  sound (cert := cert848) (fuel := 1) (by decide +kernel)
#print axioms bounded848

private def cert849 : Certificate := .bands [(5098,7262,714),(7274,7396,43),(7408,8198,261),(8209,9811,529),(9824,11597,586)]
theorem bounded849 : Bounded primes 10 4423 domain849 :=
  sound (cert := cert849) (fuel := 1) (by decide +kernel)
#print axioms bounded849

private def cert850 : Certificate := .bands [(5098,5672,193),(5683,6179,169),(6191,8597,783),(8608,9883,429),(9896,10799,300),(10811,11597,256)]
theorem bounded850 : Bounded primes 10 4423 domain850 :=
  sound (cert := cert850) (fuel := 1) (by decide +kernel)
#print axioms bounded850

private def cert851 : Certificate := .bands [(5098,5234,50),(5246,5627,129),(5638,9377,1219),(9388,9557,63),(9571,9769,68),(9781,11597,599)]
theorem bounded851 : Bounded primes 10 4423 domain851 :=
  sound (cert := cert851) (fuel := 1) (by decide +kernel)
#print axioms bounded851

private def cert852 : Certificate := .bands [(5098,6407,442),(6421,6752,109),(6763,8824,672),(8836,9332,167),(9343,10574,409),(10586,11057,159),(11068,11597,176)]
theorem bounded852 : Bounded primes 10 4423 domain852 :=
  sound (cert := cert852) (fuel := 1) (by decide +kernel)
#print axioms bounded852

private def cert853 : Certificate := .bands [(11608,12059,157)]
theorem bounded853 : Bounded primes 10 4423 domain853 :=
  sound (cert := cert853) (fuel := 1) (by decide +kernel)
#print axioms bounded853

private def cert854 : Certificate := .bands [(5098,6407,454),(6421,7607,411),(7619,9602,682),(9613,9811,73),(9824,12058,763)]
theorem bounded854 : Bounded primes 10 4423 domain854 :=
  sound (cert := cert854) (fuel := 1) (by decide +kernel)
#print axioms bounded854

private def cert855 : Certificate := .bands [(5098,6602,519),(6613,8027,490),(8038,12017,1365),(12029,12059,12)]
theorem bounded855 : Bounded primes 10 4423 domain855 :=
  sound (cert := cert855) (fuel := 1) (by decide +kernel)
#print axioms bounded855

private def cert857 : Certificate := .bands [(5098,6242,397)]
theorem bounded857 : Bounded primes 10 4423 domain857 :=
  sound (cert := cert857) (fuel := 1) (by decide +kernel)
#print axioms bounded857

private def cert860 : Certificate := .bands [(6254,7607,445),(7619,9056,472),(9067,10799,573)]
theorem bounded860 : Bounded primes 10 4423 domain860 :=
  sound (cert := cert860) (fuel := 1) (by decide +kernel)
#print axioms bounded860

private def cert861 : Certificate := .bands [(6254,6872,207),(6883,8552,549),(8563,9014,150),(9026,9452,143),(9463,10799,443)]
theorem bounded861 : Bounded primes 10 4423 domain861 :=
  sound (cert := cert861) (fuel := 1) (by decide +kernel)
#print axioms bounded861

private def cert862 : Certificate := .bands [(6254,6829,189),(6841,10694,1266),(10706,10799,36)]
theorem bounded862 : Bounded primes 10 4423 domain862 :=
  sound (cert := cert862) (fuel := 1) (by decide +kernel)
#print axioms bounded862

private def cert863 : Certificate := .bands [(6254,9497,1065),(9508,10232,243),(10246,10799,184)]
theorem bounded863 : Bounded primes 10 4423 domain863 :=
  sound (cert := cert863) (fuel := 1) (by decide +kernel)
#print axioms bounded863

private def cert864 : Certificate := .bands [(6254,6416,54),(6427,10799,1437)]
theorem bounded864 : Bounded primes 10 4423 domain864 :=
  sound (cert := cert864) (fuel := 1) (by decide +kernel)
#print axioms bounded864

private def cert865 : Certificate := .bands [(6254,8027,580),(8038,8761,243),(8773,10628,611),(10639,10799,58)]
theorem bounded865 : Bounded primes 10 4423 domain865 :=
  sound (cert := cert865) (fuel := 1) (by decide +kernel)
#print axioms bounded865

private def cert866 : Certificate := .bands [(6254,6602,117),(6613,6808,68),(6821,7264,150),(7276,9707,800),(9718,10121,133),(10132,10442,105),(10453,10576,44),(10588,10799,75)]
theorem bounded866 : Bounded primes 10 4423 domain866 :=
  sound (cert := cert866) (fuel := 1) (by decide +kernel)
#print axioms bounded866

private def cert867 : Certificate := .bands [(6254,7772,500),(7783,9248,483),(9259,10399,373),(10411,10799,134)]
theorem bounded867 : Bounded primes 10 4423 domain867 :=
  sound (cert := cert867) (fuel := 1) (by decide +kernel)
#print axioms bounded867

private def cert869 : Certificate := .bands [(6254,10019,1205),(10033,10799,248)]
theorem bounded869 : Bounded primes 10 4423 domain869 :=
  sound (cert := cert869) (fuel := 1) (by decide +kernel)
#print axioms bounded869

private def cert870 : Certificate := .bands [(6256,6767,167),(6778,9209,779),(9221,10799,506)]
theorem bounded870 : Bounded primes 10 4423 domain870 :=
  sound (cert := cert870) (fuel := 1) (by decide +kernel)
#print axioms bounded870

private def cert871 : Certificate := .bands [(6254,7396,368),(7408,8948,495),(8959,10652,540),(10663,10799,49)]
theorem bounded871 : Bounded primes 10 4423 domain871 :=
  sound (cert := cert871) (fuel := 1) (by decide +kernel)
#print axioms bounded871

private def cert872 : Certificate := .bands [(6254,8027,568),(8038,9248,391),(9259,10799,494)]
theorem bounded872 : Bounded primes 10 4423 domain872 :=
  sound (cert := cert872) (fuel := 1) (by decide +kernel)
#print axioms bounded872

private def cert873 : Certificate := .bands [(6254,7247,320),(7258,8581,428),(8597,8693,33),(8704,10576,598),(10589,10694,38),(10706,10799,34)]
theorem bounded873 : Bounded primes 10 4423 domain873 :=
  sound (cert := cert873) (fuel := 1) (by decide +kernel)
#print axioms bounded873

private def cert874 : Certificate := .bands [(6254,7439,380),(7451,8654,388),(8669,10511,588),(10523,10799,95)]
theorem bounded874 : Bounded primes 10 4423 domain874 :=
  sound (cert := cert874) (fuel := 1) (by decide +kernel)
#print axioms bounded874

private def cert875 : Certificate := .bands [(6254,6808,180),(6821,10399,1140),(10411,10474,26),(10487,10799,105)]
theorem bounded875 : Bounded primes 10 4423 domain875 :=
  sound (cert := cert875) (fuel := 1) (by decide +kernel)
#print axioms bounded875

private def cert876 : Certificate := .bands [(6254,6698,145),(6709,9917,1026),(9928,10799,282)]
theorem bounded876 : Bounded primes 10 4423 domain876 :=
  sound (cert := cert876) (fuel := 1) (by decide +kernel)
#print axioms bounded876

private def cert877 : Certificate := .bands [(6254,8993,875),(9004,10799,575)]
theorem bounded877 : Bounded primes 10 4423 domain877 :=
  sound (cert := cert877) (fuel := 1) (by decide +kernel)
#print axioms bounded877

private def cert878 : Certificate := .bands [(6254,7067,265),(7078,8402,426),(8416,10799,762)]
theorem bounded878 : Bounded primes 10 4423 domain878 :=
  sound (cert := cert878) (fuel := 1) (by decide +kernel)
#print axioms bounded878

private def cert879 : Certificate := .bands [(6254,8552,738),(8563,10799,714)]
theorem bounded879 : Bounded primes 10 4423 domain879 :=
  sound (cert := cert879) (fuel := 1) (by decide +kernel)
#print axioms bounded879

private def cert880 : Certificate := .bands [(6254,7772,486),(7783,8072,96),(8083,9962,600),(9973,10799,267)]
theorem bounded880 : Bounded primes 10 4423 domain880 :=
  sound (cert := cert880) (fuel := 1) (by decide +kernel)
#print axioms bounded880

private def cert881 : Certificate := .bands [(6254,7262,324),(7274,9811,815),(9824,10628,258),(10639,10799,56)]
theorem bounded881 : Bounded primes 10 4423 domain881 :=
  sound (cert := cert881) (fuel := 1) (by decide +kernel)
#print axioms bounded881

private def cert882 : Certificate := .bands [(6254,6557,99),(6568,8588,649),(8599,10697,671),(10708,10799,34)]
theorem bounded882 : Bounded primes 10 4423 domain882 :=
  sound (cert := cert882) (fuel := 1) (by decide +kernel)
#print axioms bounded882

private def cert883 : Certificate := .bands [(6254,7442,382),(7453,7669,73),(7681,10442,883),(10453,10799,115)]
theorem bounded883 : Bounded primes 10 4423 domain883 :=
  sound (cert := cert883) (fuel := 1) (by decide +kernel)
#print axioms bounded883

private def cert884 : Certificate := .bands [(6254,6407,53),(6421,8597,695),(8608,10513,609),(10526,10799,93)]
theorem bounded884 : Bounded primes 10 4423 domain884 :=
  sound (cert := cert884) (fuel := 1) (by decide +kernel)
#print axioms bounded884

private def cert885 : Certificate := .bands [(6254,10477,1350),(10489,10799,100)]
theorem bounded885 : Bounded primes 10 4423 domain885 :=
  sound (cert := cert885) (fuel := 1) (by decide +kernel)
#print axioms bounded885

private def cert886 : Certificate := .bands [(6254,7967,553),(7978,10799,901)]
theorem bounded886 : Bounded primes 10 4423 domain886 :=
  sound (cert := cert886) (fuel := 1) (by decide +kernel)
#print axioms bounded886

private def cert887 : Certificate := .bands [(6254,9377,999),(9388,9707,107),(9718,10799,346)]
theorem bounded887 : Bounded primes 10 4423 domain887 :=
  sound (cert := cert887) (fuel := 1) (by decide +kernel)
#print axioms bounded887

private def cert888 : Certificate := .bands [(6254,9452,1022),(9463,10799,429)]
theorem bounded888 : Bounded primes 10 4423 domain888 :=
  sound (cert := cert888) (fuel := 1) (by decide +kernel)
#print axioms bounded888

private def cert889 : Certificate := .bands [(6254,6416,55),(6427,6451,10),(6463,7894,461),(7906,9557,536),(9571,10303,234),(10316,10631,103),(10642,10799,55)]
theorem bounded889 : Bounded primes 10 4423 domain889 :=
  sound (cert := cert889) (fuel := 1) (by decide +kernel)
#print axioms bounded889

private def cert890 : Certificate := .bands [(6254,6602,113),(6613,7157,178),(7169,10799,1160)]
theorem bounded890 : Bounded primes 10 4423 domain890 :=
  sound (cert := cert890) (fuel := 1) (by decide +kernel)
#print axioms bounded890

private def cert891 : Certificate := .bands [(6254,7232,318),(7243,7264,9),(7277,8786,486),(8797,8824,10),(8836,10378,498),(10391,10799,134)]
theorem bounded891 : Bounded primes 10 4423 domain891 :=
  sound (cert := cert891) (fuel := 1) (by decide +kernel)
#print axioms bounded891

private def cert892 : Certificate := .bands [(6254,8972,870),(8984,10799,581)]
theorem bounded892 : Bounded primes 10 4423 domain892 :=
  sound (cert := cert892) (fuel := 1) (by decide +kernel)
#print axioms bounded892

private def cert893 : Certificate := .bands [(6254,7823,504),(7834,10799,949)]
theorem bounded893 : Bounded primes 10 4423 domain893 :=
  sound (cert := cert893) (fuel := 1) (by decide +kernel)
#print axioms bounded893

private def cert894 : Certificate := .bands [(6254,6829,185),(6841,7382,177),(7393,9602,707),(9613,10121,165),(10132,10799,217)]
theorem bounded894 : Bounded primes 10 4423 domain894 :=
  sound (cert := cert894) (fuel := 1) (by decide +kernel)
#print axioms bounded894

private def cert895 : Certificate := .bands [(6254,9014,882),(9026,10232,389),(10246,10799,180)]
theorem bounded895 : Bounded primes 10 4423 domain895 :=
  sound (cert := cert895) (fuel := 1) (by decide +kernel)
#print axioms bounded895

private def cert897 : Certificate := .bands [(6254,7772,470),(7783,10799,936)]
theorem bounded897 : Bounded primes 10 4423 domain897 :=
  sound (cert := cert897) (fuel := 1) (by decide +kernel)
#print axioms bounded897

private def cert898 : Certificate := .bands [(6254,6719,146),(6731,7157,133),(7169,8552,434),(8563,8581,8),(8597,10442,571),(10453,10799,112)]
theorem bounded898 : Bounded primes 10 4423 domain898 :=
  sound (cert := cert898) (fuel := 1) (by decide +kernel)
#print axioms bounded898

private def cert899 : Certificate := .bands [(6254,7247,309),(7258,7439,57),(7451,9202,550),(9214,10694,458),(10706,10799,34)]
theorem bounded899 : Bounded primes 10 4423 domain899 :=
  sound (cert := cert899) (fuel := 1) (by decide +kernel)
#print axioms bounded899

private def cert900 : Certificate := .bands [(6254,8027,549),(8038,9917,582),(9928,10799,274)]
theorem bounded900 : Bounded primes 10 4423 domain900 :=
  sound (cert := cert900) (fuel := 1) (by decide +kernel)
#print axioms bounded900

private def cert901 : Certificate := .bands [(6254,6416,53),(6427,6602,57),(6614,10511,1204),(10523,10799,90)]
theorem bounded901 : Bounded primes 10 4423 domain901 :=
  sound (cert := cert901) (fuel := 1) (by decide +kernel)
#print axioms bounded901

private def cert902 : Certificate := .bands [(6254,7967,531),(7978,9017,323),(9028,10418,433),(10429,10574,50),(10586,10799,68)]
theorem bounded902 : Bounded primes 10 4423 domain902 :=
  sound (cert := cert902) (fuel := 1) (by decide +kernel)
#print axioms bounded902

private def cert903 : Certificate := .bands [(6254,7129,272),(7141,10382,1003),(10393,10631,76),(10642,10799,52)]
theorem bounded903 : Bounded primes 10 4423 domain903 :=
  sound (cert := cert903) (fuel := 1) (by decide +kernel)
#print axioms bounded903

private def cert904 : Certificate := .bands [(6254,6976,225),(6989,8089,342),(8102,8402,98),(8416,9209,249),(9221,10799,493)]
theorem bounded904 : Bounded primes 10 4423 domain904 :=
  sound (cert := cert904) (fuel := 1) (by decide +kernel)
#print axioms bounded904

private def cert905 : Certificate := .bands [(6254,6698,141),(6709,7067,114),(7078,9454,736),(9466,10232,239),(10246,10799,176)]
theorem bounded905 : Bounded primes 10 4423 domain905 :=
  sound (cert := cert905) (fuel := 1) (by decide +kernel)
#print axioms bounded905

private def cert906 : Certificate := .bands [(6254,8993,843),(9004,9707,224),(9718,10081,113),(10093,10477,123),(10489,10799,100)]
theorem bounded906 : Bounded primes 10 4423 domain906 :=
  sound (cert := cert906) (fuel := 1) (by decide +kernel)
#print axioms bounded906

private def cert907 : Certificate := .bands [(6254,6451,62),(6463,7262,251),(7274,7382,38),(7393,8588,371),(8599,9056,143),(9067,10799,541)]
theorem bounded907 : Bounded primes 10 4423 domain907 :=
  sound (cert := cert907) (fuel := 1) (by decide +kernel)
#print axioms bounded907

private def cert908 : Certificate := .bands [(6254,7442,370),(7453,10697,1004),(10708,10798,31)]
theorem bounded908 : Bounded primes 10 4423 domain908 :=
  sound (cert := cert908) (fuel := 1) (by decide +kernel)
#print axioms bounded908

private def cert909 : Certificate := .bands [(6254,7757,466),(7768,8597,258),(8608,10799,682)]
theorem bounded909 : Bounded primes 10 4423 domain909 :=
  sound (cert := cert909) (fuel := 1) (by decide +kernel)
#print axioms bounded909

private def cert910 : Certificate := .bands [(6254,6829,180),(6841,7726,277),(7738,9962,688),(9973,10421,142),(10432,10799,119)]
theorem bounded910 : Bounded primes 10 4423 domain910 :=
  sound (cert := cert910) (fuel := 1) (by decide +kernel)
#print axioms bounded910

end Fleet687.Component.Case10
