import PatternRestriction
import FiveCatalogueGramPage00
import FiveCatalogueGramPage01
import FiveCatalogueGramPage02
import FiveCatalogueGramPage03
import FiveCatalogueGramPage04
import FiveCatalogueGramPage05
import FiveCatalogueGramPage06
import FiveCatalogueGramPage07
import FiveCatalogueGramPage08
import FiveCatalogueGramPage09
import FiveCatalogueGramPage10
import FiveCatalogueGramPage11
import FiveCatalogueGramPage12
import FiveCatalogueGramPage13
import FiveCatalogueGramPage14
import FiveCatalogueGramPage15
import FiveCatalogueGramPage16

namespace Erdos132.FiveCatalogueGram

open Erdos132.PatternRestriction Erdos132.ReflectedPattern

theorem Pattern000.no_realization :
    ¬ Realizable (colour (n := 4) (k := 1) 0x0) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern000.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern000.no_realization

theorem Pattern001.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9248000) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern001.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern001.no_realization

theorem Pattern002.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9208200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern002.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern002.no_realization

theorem Pattern003.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x1248200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern003.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern003.no_realization

theorem Pattern004.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9248200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern004.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern004.no_realization

theorem Pattern005.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9209200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern005.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern005.no_realization

theorem Pattern006.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12489200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern006.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern006.no_realization

theorem Pattern007.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa491200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern007.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern007.no_realization

theorem Pattern008.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1128a200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern008.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern008.no_realization

theorem Pattern009.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa252200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern009.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern009.no_realization

theorem Pattern010.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9452200) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern010.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern010.no_realization

theorem Pattern011.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x1040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern011.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern011.no_realization

theorem Pattern012.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12481040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern012.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern012.no_realization

theorem Pattern013.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12489040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern013.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern013.no_realization

theorem Pattern014.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12411040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern014.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern014.no_realization

theorem Pattern015.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x2491040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern015.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern015.no_realization

theorem Pattern016.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern016.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern016.no_realization

theorem Pattern017.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6c2040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern017.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern017.no_realization

theorem Pattern018.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9452040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern018.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern018.no_realization

theorem Pattern019.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6da040) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern019.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern019.no_realization

theorem Pattern020.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x1248240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern020.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern020.no_realization

theorem Pattern021.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9248240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern021.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern021.no_realization

theorem Pattern022.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12488240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern022.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern022.no_realization

theorem Pattern023.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa490240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern023.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern023.no_realization

theorem Pattern024.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9041240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern024.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern024.no_realization

theorem Pattern025.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x8241240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern025.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern025.no_realization

theorem Pattern026.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x9241240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern026.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern026.no_realization

theorem Pattern027.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12481240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern027.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern027.no_realization

theorem Pattern028.no_realization :
    ¬ Realizable (colour (n := 5) (k := 2) 0x1249240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern028.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern028.no_realization

theorem Pattern029.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12489240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern029.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern029.no_realization

theorem Pattern030.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9451240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern030.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern030.no_realization

theorem Pattern031.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11451240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern031.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern031.no_realization

theorem Pattern032.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11291240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern032.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern032.no_realization

theorem Pattern033.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9491240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern033.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern033.no_realization

theorem Pattern034.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x2491240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern034.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern034.no_realization

theorem Pattern035.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa491240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern035.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern035.no_realization

theorem Pattern036.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern036.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern036.no_realization

theorem Pattern037.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11482240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern037.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern037.no_realization

theorem Pattern038.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1124a240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern038.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern038.no_realization

theorem Pattern039.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1244a240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern039.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern039.no_realization

theorem Pattern040.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1228a240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern040.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern040.no_realization

theorem Pattern041.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa48a240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern041.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern041.no_realization

theorem Pattern042.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1248a240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern042.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern042.no_realization

theorem Pattern043.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136ca240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern043.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern043.no_realization

theorem Pattern044.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11252240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern044.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern044.no_realization

theorem Pattern045.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9452240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern045.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern045.no_realization

theorem Pattern046.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9292240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern046.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern046.no_realization

theorem Pattern047.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa492240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern047.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern047.no_realization

theorem Pattern048.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x116d2240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern048.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern048.no_realization

theorem Pattern049.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136d2240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern049.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern049.no_realization

theorem Pattern050.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xa69a240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern050.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern050.no_realization

theorem Pattern051.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136da240) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern051.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern051.no_realization

theorem Pattern052.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11488440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern052.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern052.no_realization

theorem Pattern053.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x2081440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern053.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern053.no_realization

theorem Pattern054.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x10481440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern054.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern054.no_realization

theorem Pattern055.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11481440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern055.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern055.no_realization

theorem Pattern056.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12449440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern056.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern056.no_realization

theorem Pattern057.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12289440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern057.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern057.no_realization

theorem Pattern058.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11489440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern058.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern058.no_realization

theorem Pattern059.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa489440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern059.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern059.no_realization

theorem Pattern060.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12489440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern060.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern060.no_realization

theorem Pattern061.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12211440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern061.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern061.no_realization

theorem Pattern062.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x2411440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern062.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern062.no_realization

theorem Pattern063.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12411440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern063.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern063.no_realization

theorem Pattern064.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11251440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern064.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern064.no_realization

theorem Pattern065.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9451440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern065.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern065.no_realization

theorem Pattern066.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11451440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern066.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern066.no_realization

theorem Pattern067.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x2451440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern067.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern067.no_realization

theorem Pattern068.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa451440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern068.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern068.no_realization

theorem Pattern069.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12451440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern069.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern069.no_realization

theorem Pattern070.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9091440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern070.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern070.no_realization

theorem Pattern071.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x2491440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern071.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern071.no_realization

theorem Pattern072.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa491440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern072.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern072.no_realization

theorem Pattern073.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern073.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern073.no_realization

theorem Pattern074.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b691440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern074.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern074.no_realization

theorem Pattern075.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12699440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern075.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern075.no_realization

theorem Pattern076.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11242440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern076.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern076.no_realization

theorem Pattern077.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9442440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern077.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern077.no_realization

theorem Pattern078.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1244a440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern078.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern078.no_realization

theorem Pattern079.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1228a440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern079.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern079.no_realization

theorem Pattern080.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1148a440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern080.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern080.no_realization

theorem Pattern081.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa48a440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern081.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern081.no_realization

theorem Pattern082.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6ca440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern082.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern082.no_realization

theorem Pattern083.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12452440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern083.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern083.no_realization

theorem Pattern084.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x83440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern084.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern084.no_realization

theorem Pattern085.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x483440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern085.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern085.no_realization

theorem Pattern086.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12483440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern086.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern086.no_realization

theorem Pattern087.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x24883440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern087.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern087.no_realization

theorem Pattern088.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a28b440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern088.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern088.no_realization

theorem Pattern089.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a6cb440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern089.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern089.no_realization

theorem Pattern090.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12413440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern090.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern090.no_realization

theorem Pattern091.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x19453440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern091.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern091.no_realization

theorem Pattern092.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a453440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern092.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern092.no_realization

theorem Pattern093.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12493440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern093.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern093.no_realization

theorem Pattern094.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x24893440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern094.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern094.no_realization

theorem Pattern095.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b45b440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern095.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern095.no_realization

theorem Pattern096.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1265b440) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern096.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern096.no_realization

theorem Pattern097.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491408) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern097.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern097.no_realization

theorem Pattern098.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b691408) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern098.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern098.no_realization

theorem Pattern099.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136d1408) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern099.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern099.no_realization

theorem Pattern100.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12488048) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern100.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern100.no_realization

theorem Pattern101.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12480248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern101.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern101.no_realization

theorem Pattern102.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9449248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern102.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern102.no_realization

theorem Pattern103.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa449248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern103.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern103.no_realization

theorem Pattern104.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12449248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern104.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern104.no_realization

theorem Pattern105.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern105.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern105.no_realization

theorem Pattern106.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x92248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern106.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern106.no_realization

theorem Pattern107.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12292248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern107.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern107.no_realization

theorem Pattern108.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x11692248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern108.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern108.no_realization

theorem Pattern109.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x13692248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern109.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern109.no_realization

theorem Pattern110.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b692248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern110.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern110.no_realization

theorem Pattern111.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d2248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern111.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern111.no_realization

theorem Pattern112.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9449448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern112.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern112.no_realization

theorem Pattern113.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12489448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern113.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern113.no_realization

theorem Pattern114.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x9689448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern114.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern114.no_realization

theorem Pattern115.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12689448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern115.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern115.no_realization

theorem Pattern116.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1a8c9448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern116.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern116.no_realization

theorem Pattern117.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x91448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern117.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern117.no_realization

theorem Pattern118.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12291448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern118.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern118.no_realization

theorem Pattern119.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11491448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern119.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern119.no_realization

theorem Pattern120.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa491448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern120.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern120.no_realization

theorem Pattern121.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern121.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern121.no_realization

theorem Pattern122.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b691448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern122.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern122.no_realization

theorem Pattern123.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xb459448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern123.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern123.no_realization

theorem Pattern124.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xa659448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern124.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern124.no_realization

theorem Pattern125.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a699448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern125.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern125.no_realization

theorem Pattern126.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a4d9448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern126.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern126.no_realization

theorem Pattern127.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d9448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern127.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern127.no_realization

theorem Pattern128.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x944a448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern128.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern128.no_realization

theorem Pattern129.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x964a448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern129.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern129.no_realization

theorem Pattern130.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x52448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern130.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern130.no_realization

theorem Pattern131.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12252448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern131.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern131.no_realization

theorem Pattern132.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12452448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern132.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern132.no_realization

theorem Pattern133.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12652448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern133.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern133.no_realization

theorem Pattern134.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b652448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern134.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern134.no_realization

theorem Pattern135.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9492448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern135.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern135.no_realization

theorem Pattern136.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11492448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern136.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern136.no_realization

theorem Pattern137.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x13692448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern137.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern137.no_realization

theorem Pattern138.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1349a448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern138.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern138.no_realization

theorem Pattern139.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xda448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern139.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern139.no_realization

theorem Pattern140.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x132da448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern140.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern140.no_realization

theorem Pattern141.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x134da448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern141.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern141.no_realization

theorem Pattern142.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a6da448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern142.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern142.no_realization

theorem Pattern143.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136da448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern143.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern143.no_realization

theorem Pattern144.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x198da448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern144.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern144.no_realization

theorem Pattern145.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x134d3448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern145.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern145.no_realization

theorem Pattern146.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a29b448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern146.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern146.no_realization

theorem Pattern147.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1269b448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern147.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern147.no_realization

theorem Pattern148.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a69b448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern148.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern148.no_realization

theorem Pattern149.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x94db448) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern149.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern149.no_realization

theorem Pattern150.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x824a088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern150.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern150.no_realization

theorem Pattern151.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1208a088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern151.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern151.no_realization

theorem Pattern152.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1048a088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern152.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern152.no_realization

theorem Pattern153.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b0ca088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern153.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern153.no_realization

theorem Pattern154.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x186ca088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern154.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern154.no_realization

theorem Pattern155.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6ca088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern155.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern155.no_realization

theorem Pattern156.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1249a088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern156.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern156.no_realization

theorem Pattern157.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x824b088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern157.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern157.no_realization

theorem Pattern158.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x134e3088) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern158.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern158.no_realization

theorem Pattern159.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa449288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern159.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern159.no_realization

theorem Pattern160.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa44a288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern160.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern160.no_realization

theorem Pattern161.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x1228a288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern161.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern161.no_realization

theorem Pattern162.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1168a288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern162.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern162.no_realization

theorem Pattern163.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4ca288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern163.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern163.no_realization

theorem Pattern164.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6ca288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern164.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern164.no_realization

theorem Pattern165.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b65a288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern165.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern165.no_realization

theorem Pattern166.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b2da288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern166.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern166.no_realization

theorem Pattern167.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xa65b288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern167.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern167.no_realization

theorem Pattern168.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x21923288) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern168.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern168.no_realization

theorem Pattern169.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9248488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern169.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern169.no_realization

theorem Pattern170.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x13649488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern170.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern170.no_realization

theorem Pattern171.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11291488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern171.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern171.no_realization

theorem Pattern172.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa291488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern172.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern172.no_realization

theorem Pattern173.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12291488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern173.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern173.no_realization

theorem Pattern174.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0xa491488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern174.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern174.no_realization

theorem Pattern175.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12491488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern175.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern175.no_realization

theorem Pattern176.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b691488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern176.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern176.no_realization

theorem Pattern177.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6d1488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern177.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern177.no_realization

theorem Pattern178.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d9488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern178.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern178.no_realization

theorem Pattern179.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136d9488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern179.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern179.no_realization

theorem Pattern180.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11482488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern180.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern180.no_realization

theorem Pattern181.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xb64a488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern181.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern181.no_realization

theorem Pattern182.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1368a488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern182.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern182.no_realization

theorem Pattern183.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12052488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern183.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern183.no_realization

theorem Pattern184.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x9292488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern184.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern184.no_realization

theorem Pattern185.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x11292488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern185.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern185.no_realization

theorem Pattern186.no_realization :
    ¬ Realizable (colour (n := 5) (k := 3) 0x12292488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern186.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern186.no_realization

theorem Pattern187.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b292488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern187.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern187.no_realization

theorem Pattern188.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a492488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern188.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern188.no_realization

theorem Pattern189.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x126d2488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern189.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern189.no_realization

theorem Pattern190.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a6d2488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern190.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern190.no_realization

theorem Pattern191.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6d2488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern191.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern191.no_realization

theorem Pattern192.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1249a488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern192.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern192.no_realization

theorem Pattern193.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1269a488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern193.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern193.no_realization

theorem Pattern194.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1289a488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern194.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern194.no_realization

theorem Pattern195.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x2489a488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern195.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern195.no_realization

theorem Pattern196.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a2da488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern196.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern196.no_realization

theorem Pattern197.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a4da488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern197.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern197.no_realization

theorem Pattern198.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x116c3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern198.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern198.no_realization

theorem Pattern199.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x13293488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern199.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern199.no_realization

theorem Pattern200.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b293488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern200.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern200.no_realization

theorem Pattern201.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12493488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern201.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern201.no_realization

theorem Pattern202.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a493488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern202.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern202.no_realization

theorem Pattern203.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x22493488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern203.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern203.no_realization

theorem Pattern204.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x132d3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern204.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern204.no_realization

theorem Pattern205.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b2d3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern205.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern205.no_realization

theorem Pattern206.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern206.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern206.no_realization

theorem Pattern207.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a6d3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern207.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern207.no_realization

theorem Pattern208.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136d3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern208.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern208.no_realization

theorem Pattern209.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1269b488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern209.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern209.no_realization

theorem Pattern210.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x2269b488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern210.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern210.no_realization

theorem Pattern211.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x122db488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern211.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern211.no_realization

theorem Pattern212.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x132db488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern212.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern212.no_realization

theorem Pattern213.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136db488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern213.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern213.no_realization

theorem Pattern214.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b91b488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern214.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern214.no_realization

theorem Pattern215.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x138e3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern215.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern215.no_realization

theorem Pattern216.no_realization :
    ¬ Realizable (colour (n := 5) (k := 6) 0x13ae3488) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern216.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern216.no_realization

theorem Pattern217.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b700688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern217.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern217.no_realization

theorem Pattern218.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b718688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern218.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern218.no_realization

theorem Pattern219.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xa649688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern219.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern219.no_realization

theorem Pattern220.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x12691688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern220.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern220.no_realization

theorem Pattern221.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xd1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern221.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern221.no_realization

theorem Pattern222.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a2d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern222.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern222.no_realization

theorem Pattern223.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern223.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern223.no_realization

theorem Pattern224.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xa6d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern224.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern224.no_realization

theorem Pattern225.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a6d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern225.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern225.no_realization

theorem Pattern226.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern226.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern226.no_realization

theorem Pattern227.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x118d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern227.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern227.no_realization

theorem Pattern228.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0xa8d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern228.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern228.no_realization

theorem Pattern229.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x248d1688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern229.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern229.no_realization

theorem Pattern230.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a2d9688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern230.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern230.no_realization

theorem Pattern231.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0xb64a688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern231.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern231.no_realization

theorem Pattern232.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1368a688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern232.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern232.no_realization

theorem Pattern233.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x2390a688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern233.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern233.no_realization

theorem Pattern234.no_realization :
    ¬ Realizable (colour (n := 5) (k := 6) 0x23b0a688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern234.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern234.no_realization

theorem Pattern235.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b2d2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern235.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern235.no_realization

theorem Pattern236.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern236.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern236.no_realization

theorem Pattern237.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6d2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern237.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern237.no_realization

theorem Pattern238.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a29a688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern238.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern238.no_realization

theorem Pattern239.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x122da688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern239.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern239.no_realization

theorem Pattern240.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b2da688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern240.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern240.no_realization

theorem Pattern241.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6da688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern241.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern241.no_realization

theorem Pattern242.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x248da688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern242.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern242.no_realization

theorem Pattern243.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0xe2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern243.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern243.no_realization

theorem Pattern244.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x120e2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern244.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern244.no_realization

theorem Pattern245.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x124e2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern245.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern245.no_realization

theorem Pattern246.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b4e2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern246.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern246.no_realization

theorem Pattern247.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b6e2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern247.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern247.no_realization

theorem Pattern248.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b8e2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern248.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern248.no_realization

theorem Pattern249.no_realization :
    ¬ Realizable (colour (n := 5) (k := 6) 0x1bae2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern249.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern249.no_realization

theorem Pattern250.no_realization :
    ¬ Realizable (colour (n := 5) (k := 6) 0x2dae2688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern250.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern250.no_realization

theorem Pattern251.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x23322688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern251.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern251.no_realization

theorem Pattern252.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x944b688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern252.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern252.no_realization

theorem Pattern253.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x908b688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern253.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern253.no_realization

theorem Pattern254.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1208b688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern254.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern254.no_realization

theorem Pattern255.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1328b688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern255.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern255.no_realization

theorem Pattern256.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b693688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern256.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern256.no_realization

theorem Pattern257.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b4d3688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern257.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern257.no_realization

theorem Pattern258.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x136d3688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern258.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern258.no_realization

theorem Pattern259.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b6d3688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern259.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern259.no_realization

theorem Pattern260.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x248d3688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern260.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern260.no_realization

theorem Pattern261.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x24913688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern261.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern261.no_realization

theorem Pattern262.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1b45b688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern262.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern262.no_realization

theorem Pattern263.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1329b688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern263.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern263.no_realization

theorem Pattern264.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x1a2db688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern264.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern264.no_realization

theorem Pattern265.no_realization :
    ¬ Realizable (colour (n := 5) (k := 4) 0x194db688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern265.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern265.no_realization

theorem Pattern266.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1b4d4688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern266.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern266.no_realization

theorem Pattern267.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x234d4688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern267.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern267.no_realization

theorem Pattern268.no_realization :
    ¬ Realizable (colour (n := 5) (k := 6) 0x2b4d4688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern268.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern268.no_realization

theorem Pattern269.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1429c688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern269.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern269.no_realization

theorem Pattern270.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0x1c29c688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern270.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern270.no_realization

theorem Pattern271.no_realization :
    ¬ Realizable (colour (n := 5) (k := 5) 0xa724688) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Pattern271.forced p injective x distinct measured
  norm_num at impossible

#print axioms Pattern271.no_realization

end Erdos132.FiveCatalogueGram
