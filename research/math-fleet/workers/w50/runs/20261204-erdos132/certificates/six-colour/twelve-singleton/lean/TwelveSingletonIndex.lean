import TwelveSingletonBuckets00
import TwelveSingletonBuckets01
import TwelveSingletonBuckets02
import TwelveSingletonBuckets03
import TwelveSingletonBuckets04
import TwelveSingletonBuckets05
import TwelveSingletonBuckets06
import TwelveSingletonBuckets07
import TwelveSingletonBuckets08
import TwelveSingletonBuckets09
import TwelveSingletonBuckets10
import TwelveSingletonBuckets11
import TwelveSingletonBuckets12
import TwelveSingletonBuckets13
import TwelveSingletonBuckets14
import TwelveSingletonBuckets15
import TwelveSingletonBuckets16
import TwelveSingletonBuckets17
import TwelveSingletonBuckets18
import TwelveSingletonBuckets19
import TwelveSingletonBuckets20
import TwelveSingletonBuckets21
import TwelveSingletonBuckets22
import TwelveSingletonBuckets23
import TwelveSingletonBuckets24
import TwelveSingletonBuckets25
import TwelveSingletonBuckets26
import TwelveSingletonBuckets27
import TwelveSingletonBuckets28
import TwelveSingletonBuckets29

namespace Erdos132.TwelveSingleton

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def index : Tree :=
  (.fork 6140264599501456261641556797
    (.fork 5787170883436751234737591292
      (.fork 5489822742685600844846490961
        (.fork 5489509966105492495961532929
          bucketPage00
          (.fork 5489822741418887038752924261
            bucketPage01
            bucketPage02))
        (.fork 5499318530320128506071101569
          (.fork 5490312566718384353350431686
            bucketPage03
            bucketPage04)
          (.fork 5542066237054938103101001398
            bucketPage05
            bucketPage06)))
      (.fork 6136566726705817227526695196
        (.fork 6080924143311766611774589713
          (.fork 6080868263957289695778495963
            bucketPage07
            bucketPage08)
          (.fork 6081292664097098351654402314
            bucketPage09
            bucketPage10))
        (.fork 6139477616415785789517062734
          (.fork 6137037551271285052181826607
            bucketPage11
            bucketPage12)
          (.fork 6139500847302245238521445584
            bucketPage13
            bucketPage14))))
    (.fork 7896956560609127922663261032
      (.fork 7599896942494334067341225526
        (.fork 6381509742605055806606872792
          bucketPage15
          (.fork 6459782188962897352244304679
            bucketPage16
            bucketPage17))
        (.fork 7891126407407034801412991584
          (.fork 7891126406689641155253304531
            bucketPage18
            bucketPage19)
          (.fork 7891481121477869689857552011
            bucketPage20
            bucketPage21)))
      (.fork 7955239525781439801672570324
        (.fork 7897348394857157714732680444
          (.fork 7896993813512112774245291092
            bucketPage22
            bucketPage23)
          (.fork 7950196413419951370328617134
            bucketPage24
            bucketPage25))
        (.fork 7958965203045176684321992209
          (.fork 7958466557881640378171633008
            bucketPage26
            bucketPage27)
          (.fork 8002075738058852224456554949
            bucketPage28
            bucketPage29)))))

theorem reverseChecked : index.checked inputs=true := by
  change ((((bucketPage00.checked inputs && (bucketPage01.checked inputs && bucketPage02.checked inputs)) && ((bucketPage03.checked inputs && bucketPage04.checked inputs) && (bucketPage05.checked inputs && bucketPage06.checked inputs))) && (((bucketPage07.checked inputs && bucketPage08.checked inputs) && (bucketPage09.checked inputs && bucketPage10.checked inputs)) && ((bucketPage11.checked inputs && bucketPage12.checked inputs) && (bucketPage13.checked inputs && bucketPage14.checked inputs)))) && (((bucketPage15.checked inputs && (bucketPage16.checked inputs && bucketPage17.checked inputs)) && ((bucketPage18.checked inputs && bucketPage19.checked inputs) && (bucketPage20.checked inputs && bucketPage21.checked inputs))) && (((bucketPage22.checked inputs && bucketPage23.checked inputs) && (bucketPage24.checked inputs && bucketPage25.checked inputs)) && ((bucketPage26.checked inputs && bucketPage27.checked inputs) && (bucketPage28.checked inputs && bucketPage29.checked inputs)))))=true
  rw [checked00,checked01,checked02,checked03,checked04,checked05,checked06,checked07,checked08,checked09,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29]

theorem exactStats : index.stats=⟨450,861,1305,444⟩ := by
  change (Stats.plus (Stats.plus (Stats.plus (Stats.plus bucketPage00.stats (Stats.plus bucketPage01.stats bucketPage02.stats)) (Stats.plus (Stats.plus bucketPage03.stats bucketPage04.stats) (Stats.plus bucketPage05.stats bucketPage06.stats))) (Stats.plus (Stats.plus (Stats.plus bucketPage07.stats bucketPage08.stats) (Stats.plus bucketPage09.stats bucketPage10.stats)) (Stats.plus (Stats.plus bucketPage11.stats bucketPage12.stats) (Stats.plus bucketPage13.stats bucketPage14.stats)))) (Stats.plus (Stats.plus (Stats.plus bucketPage15.stats (Stats.plus bucketPage16.stats bucketPage17.stats)) (Stats.plus (Stats.plus bucketPage18.stats bucketPage19.stats) (Stats.plus bucketPage20.stats bucketPage21.stats))) (Stats.plus (Stats.plus (Stats.plus bucketPage22.stats bucketPage23.stats) (Stats.plus bucketPage24.stats bucketPage25.stats)) (Stats.plus (Stats.plus bucketPage26.stats bucketPage27.stats) (Stats.plus bucketPage28.stats bucketPage29.stats)))))=_
  rw [stats00,stats01,stats02,stats03,stats04,stats05,stats06,stats07,stats08,stats09,stats10,stats11,stats12,stats13,stats14,stats15,stats16,stats17,stats18,stats19,stats20,stats21,stats22,stats23,stats24,stats25,stats26,stats27,stats28,stats29]

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.reverseChecked
#print axioms Erdos132.TwelveSingleton.exactStats
