import BankCache

namespace A379773.FiniteBank

def row192 : Row := ⟨31310360754449740989853392902937600000, 1590240, [13, 8, 5, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row192_valid : row192.Valid := by
  change Admissible [13, 8, 5, 5, 4, 3, 3, 3, 3, 2] ∧ value [13, 8, 5, 5, 4, 3, 3, 3, 3, 2] = 31310360754449740989853392902937600000 ∧ score [13, 8, 5, 5, 4, 3, 3, 3, 3, 2] = 1590240
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 5, 4, 3, 3, 3, 3, 2] = 31310360754449740989853392902937600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row193 : Row := ⟨156551803772248704949266964514688000000, 1901088, [13, 8, 6, 5, 4, 3, 3, 3, 3, 2]⟩
theorem row193_valid : row193.Valid := by
  change Admissible [13, 8, 6, 5, 4, 3, 3, 3, 3, 2] ∧ value [13, 8, 6, 5, 4, 3, 3, 3, 3, 2] = 156551803772248704949266964514688000000 ∧ score [13, 8, 6, 5, 4, 3, 3, 3, 3, 2] = 1901088
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 3, 3, 3, 3, 2] = 156551803772248704949266964514688000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row194 : Row := ⟨2035173449039233164340470538690944000000, 2514816, [13, 8, 6, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row194_valid : row194.Valid := by
  change Admissible [13, 8, 6, 5, 4, 4, 3, 3, 3, 2] ∧ value [13, 8, 6, 5, 4, 4, 3, 3, 3, 2] = 2035173449039233164340470538690944000000 ∧ score [13, 8, 6, 5, 4, 4, 3, 3, 3, 2] = 2514816
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 4, 3, 3, 3, 2] = 2035173449039233164340470538690944000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row195 : Row := ⟨4540002309395212443528741970925952000000, 2831328, [13, 8, 6, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row195_valid : row195.Valid := by
  change Admissible [13, 8, 6, 5, 4, 3, 3, 3, 3, 3] ∧ value [13, 8, 6, 5, 4, 3, 3, 3, 3, 3] = 4540002309395212443528741970925952000000 ∧ score [13, 8, 6, 5, 4, 3, 3, 3, 3, 3] = 2831328
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 3, 3, 3, 3, 3] = 4540002309395212443528741970925952000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row196 : Row := ⟨6105520347117699493021411616072832000000, 2834496, [13, 9, 6, 5, 4, 4, 3, 3, 3, 2]⟩
theorem row196_valid : row196.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 3, 3, 3, 2] ∧ value [13, 9, 6, 5, 4, 4, 3, 3, 3, 2] = 6105520347117699493021411616072832000000 ∧ score [13, 9, 6, 5, 4, 4, 3, 3, 3, 2] = 2834496
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 3, 3, 3, 2] = 6105520347117699493021411616072832000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row197 : Row := ⟨8431432860305394537981949374576768000000, 2993472, [13, 8, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row197_valid : row197.Valid := by
  change Admissible [13, 8, 6, 4, 4, 4, 3, 3, 3, 3] ∧ value [13, 8, 6, 4, 4, 4, 3, 3, 3, 3] = 8431432860305394537981949374576768000000 ∧ score [13, 8, 6, 4, 4, 4, 3, 3, 3, 3] = 2993472
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 4, 4, 4, 3, 3, 3, 3] = 8431432860305394537981949374576768000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row198 : Row := ⟨11804006004427552353174729124407475200000, 3131088, [13, 8, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row198_valid : row198.Valid := by
  change Admissible [13, 8, 5, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 8, 5, 5, 4, 4, 3, 3, 3, 3] = 11804006004427552353174729124407475200000 ∧ score [13, 8, 5, 5, 4, 4, 3, 3, 3, 3] = 3131088
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 5, 5, 4, 4, 3, 3, 3, 3] = 11804006004427552353174729124407475200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row199 : Row := ⟨13620006928185637330586225912777856000000, 3187368, [13, 9, 6, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row199_valid : row199.Valid := by
  change Admissible [13, 9, 6, 5, 4, 3, 3, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 3, 3, 3, 3, 3] = 13620006928185637330586225912777856000000 ∧ score [13, 9, 6, 5, 4, 3, 3, 3, 3, 3] = 3187368
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 3, 3, 3, 3, 3] = 13620006928185637330586225912777856000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row200 : Row := ⟨19673343340712587255291215207345792000000, 3282768, [13, 7, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row200_valid : row200.Valid := by
  change Admissible [13, 7, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 7, 6, 5, 4, 4, 3, 3, 3, 3] = 19673343340712587255291215207345792000000 ∧ score [13, 7, 6, 5, 4, 4, 3, 3, 3, 3] = 3282768
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 7, 6, 5, 4, 4, 3, 3, 3, 3] = 19673343340712587255291215207345792000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row201 : Row := ⟨25294298580916183613945848123730304000000, 3371904, [13, 9, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row201_valid : row201.Valid := by
  change Admissible [13, 9, 6, 4, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 6, 4, 4, 4, 3, 3, 3, 3] = 25294298580916183613945848123730304000000 ∧ score [13, 9, 6, 4, 4, 4, 3, 3, 3, 3] = 3371904
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 4, 4, 4, 3, 3, 3, 3] = 25294298580916183613945848123730304000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row202 : Row := ⟨27240013856371274661172451825555712000000, 3428736, [14, 9, 6, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row202_valid : row202.Valid := by
  change Admissible [14, 9, 6, 5, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 6, 5, 4, 3, 3, 3, 3, 3] = 27240013856371274661172451825555712000000 ∧ score [14, 9, 6, 5, 4, 3, 3, 3, 3, 3] = 3428736
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 3, 3, 3, 3, 3] = 27240013856371274661172451825555712000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row203 : Row := ⟨29510015011068880882936822811018688000000, 3450816, [12, 8, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row203_valid : row203.Valid := by
  change Admissible [12, 8, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [12, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 29510015011068880882936822811018688000000 ∧ score [12, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 3450816
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 29510015011068880882936822811018688000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row204 : Row := ⟨35412018013282657059524187373222425600000, 3524640, [13, 9, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row204_valid : row204.Valid := by
  change Admissible [13, 9, 5, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 5, 5, 4, 4, 3, 3, 3, 3] = 35412018013282657059524187373222425600000 ∧ score [13, 9, 5, 5, 4, 4, 3, 3, 3, 3] = 3524640
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 5, 5, 4, 4, 3, 3, 3, 3] = 35412018013282657059524187373222425600000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row205 : Row := ⟨50588597161832367227891696247460608000000, 3626016, [14, 9, 6, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row205_valid : row205.Valid := by
  change Admissible [14, 9, 6, 4, 4, 4, 3, 3, 3, 3] ∧ value [14, 9, 6, 4, 4, 4, 3, 3, 3, 3] = 50588597161832367227891696247460608000000 ∧ score [14, 9, 6, 4, 4, 4, 3, 3, 3, 3] = 3626016
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 4, 4, 4, 3, 3, 3, 3] = 50588597161832367227891696247460608000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row206 : Row := ⟨59020030022137761765873645622037376000000, 3741696, [13, 8, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row206_valid : row206.Valid := by
  change Admissible [13, 8, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 59020030022137761765873645622037376000000 ∧ score [13, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 3741696
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 59020030022137761765873645622037376000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row207 : Row := ⟨70824036026565314119048374746444851200000, 3791392, [14, 9, 5, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row207_valid : row207.Valid := by
  change Admissible [14, 9, 5, 5, 4, 4, 3, 3, 3, 3] ∧ value [14, 9, 5, 5, 4, 4, 3, 3, 3, 3] = 70824036026565314119048374746444851200000 ∧ score [14, 9, 5, 5, 4, 4, 3, 3, 3, 3] = 3791392
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 5, 5, 4, 4, 3, 3, 3, 3] = 70824036026565314119048374746444851200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row208 : Row := ⟨88530045033206642648810468433056064000000, 3885696, [12, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row208_valid : row208.Valid := by
  change Admissible [12, 9, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [12, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 88530045033206642648810468433056064000000 ∧ score [12, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 3885696
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [12, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 88530045033206642648810468433056064000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row209 : Row := ⟨118040060044275523531747291244074752000000, 4024032, [14, 8, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row209_valid : row209.Valid := by
  change Admissible [14, 8, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [14, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 118040060044275523531747291244074752000000 ∧ score [14, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 4024032
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 6, 5, 4, 4, 3, 3, 3, 3] = 118040060044275523531747291244074752000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row210 : Row := ⟨177060090066413285297620936866112128000000, 4212576, [13, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row210_valid : row210.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 177060090066413285297620936866112128000000 ∧ score [13, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 4212576
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 177060090066413285297620936866112128000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row211 : Row := ⟨295100150110688808829368228110186880000000, 4367232, [13, 8, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row211_valid : row211.Valid := by
  change Admissible [13, 8, 7, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 8, 7, 5, 4, 4, 3, 3, 3, 3] = 295100150110688808829368228110186880000000 ∧ score [13, 8, 7, 5, 4, 4, 3, 3, 3, 3] = 4367232
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 7, 5, 4, 4, 3, 3, 3, 3] = 295100150110688808829368228110186880000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row212 : Row := ⟨354120180132826570595241873732224256000000, 4530912, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row212_valid : row212.Valid := by
  change Admissible [14, 9, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [14, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 354120180132826570595241873732224256000000 ∧ score [14, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 4530912
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 354120180132826570595241873732224256000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row213 : Row := ⟨531180270199239855892862810598336384000000, 4671504, [13, 10, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row213_valid : row213.Valid := by
  change Admissible [13, 10, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 10, 6, 5, 4, 4, 3, 3, 3, 3] = 531180270199239855892862810598336384000000 ∧ score [13, 10, 6, 5, 4, 4, 3, 3, 3, 3] = 4671504
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 10, 6, 5, 4, 4, 3, 3, 3, 3] = 531180270199239855892862810598336384000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row214 : Row := ⟨708240360265653141190483747464448512000000, 4857792, [15, 9, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row214_valid : row214.Valid := by
  change Admissible [15, 9, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [15, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 708240360265653141190483747464448512000000 ∧ score [15, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 4857792
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [15, 9, 6, 5, 4, 4, 3, 3, 3, 3] = 708240360265653141190483747464448512000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row215 : Row := ⟨885300450332066426488104684330560640000000, 4915440, [13, 9, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row215_valid : row215.Valid := by
  change Admissible [13, 9, 7, 5, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 7, 5, 4, 4, 3, 3, 3, 3] = 885300450332066426488104684330560640000000 ∧ score [13, 9, 7, 5, 4, 4, 3, 3, 3, 3] = 4915440
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 7, 5, 4, 4, 3, 3, 3, 3] = 885300450332066426488104684330560640000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row216 : Row := ⟨1003340510376341950019851975574635392000000, 4938912, [13, 8, 6, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row216_valid : row216.Valid := by
  change Admissible [13, 8, 6, 5, 4, 4, 4, 3, 3, 3] ∧ value [13, 8, 6, 5, 4, 4, 4, 3, 3, 3] = 1003340510376341950019851975574635392000000 ∧ score [13, 8, 6, 5, 4, 4, 4, 3, 3, 3] = 4938912
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 4, 4, 3, 3, 3] = 1003340510376341950019851975574635392000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row217 : Row := ⟨1062360540398479711785725621196672768000000, 5024136, [14, 10, 6, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row217_valid : row217.Valid := by
  change Admissible [14, 10, 6, 5, 4, 4, 3, 3, 3, 3] ∧ value [14, 10, 6, 5, 4, 4, 3, 3, 3, 3] = 1062360540398479711785725621196672768000000 ∧ score [14, 10, 6, 5, 4, 4, 3, 3, 3, 3] = 5024136
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 10, 6, 5, 4, 4, 3, 3, 3, 3] = 1062360540398479711785725621196672768000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row218 : Row := ⟨1239420630464892997083346558062784896000000, 5033376, [13, 9, 6, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row218_valid : row218.Valid := by
  change Admissible [13, 9, 6, 6, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 6, 6, 4, 4, 3, 3, 3, 3] = 1239420630464892997083346558062784896000000 ∧ score [13, 9, 6, 6, 4, 4, 3, 3, 3, 3] = 5033376
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 6, 4, 4, 3, 3, 3, 3] = 1239420630464892997083346558062784896000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row219 : Row := ⟨1770600900664132852976209368661121280000000, 5287488, [14, 9, 7, 5, 4, 4, 3, 3, 3, 3]⟩
theorem row219_valid : row219.Valid := by
  change Admissible [14, 9, 7, 5, 4, 4, 3, 3, 3, 3] ∧ value [14, 9, 7, 5, 4, 4, 3, 3, 3, 3] = 1770600900664132852976209368661121280000000 ∧ score [14, 9, 7, 5, 4, 4, 3, 3, 3, 3] = 5287488
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 7, 5, 4, 4, 3, 3, 3, 3] = 1770600900664132852976209368661121280000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row220 : Row := ⟨2478841260929785994166693116125569792000000, 5413104, [14, 9, 6, 6, 4, 4, 3, 3, 3, 3]⟩
theorem row220_valid : row220.Valid := by
  change Admissible [14, 9, 6, 6, 4, 4, 3, 3, 3, 3] ∧ value [14, 9, 6, 6, 4, 4, 3, 3, 3, 3] = 2478841260929785994166693116125569792000000 ∧ score [14, 9, 6, 6, 4, 4, 3, 3, 3, 3] = 5413104
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 6, 4, 4, 3, 3, 3, 3] = 2478841260929785994166693116125569792000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row221 : Row := ⟨3010021531129025850059555926723906176000000, 5560992, [13, 9, 6, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row221_valid : row221.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 4, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 4, 4, 3, 3, 3] = 3010021531129025850059555926723906176000000 ∧ score [13, 9, 6, 5, 4, 4, 4, 3, 3, 3] = 5560992
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 4, 3, 3, 3] = 3010021531129025850059555926723906176000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row222 : Row := ⟨3895321981461092276547660611054466816000000, 5655792, [14, 9, 6, 5, 5, 4, 3, 3, 3, 3]⟩
theorem row222_valid : row222.Valid := by
  change Admissible [14, 9, 6, 5, 5, 4, 3, 3, 3, 3] ∧ value [14, 9, 6, 5, 5, 4, 3, 3, 3, 3] = 3895321981461092276547660611054466816000000 ∧ score [14, 9, 6, 5, 5, 4, 3, 3, 3, 3] = 5655792
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 5, 4, 3, 3, 3, 3] = 3895321981461092276547660611054466816000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row223 : Row := ⟨6020043062258051700119111853447812352000000, 5980224, [14, 9, 6, 5, 4, 4, 4, 3, 3, 3]⟩
theorem row223_valid : row223.Valid := by
  change Admissible [14, 9, 6, 5, 4, 4, 4, 3, 3, 3] ∧ value [14, 9, 6, 5, 4, 4, 4, 3, 3, 3] = 6020043062258051700119111853447812352000000 ∧ score [14, 9, 6, 5, 4, 4, 4, 3, 3, 3] = 5980224
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 4, 4, 3, 3, 3] = 6020043062258051700119111853447812352000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row224 : Row := ⟨56718248851274389057004573442777918336000000, 7724736, [13, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row224_valid : row224.Valid := by
  change Admissible [13, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2] ∧ value [13, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 56718248851274389057004573442777918336000000 ∧ score [13, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 7724736
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 56718248851274389057004573442777918336000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row225 : Row := ⟨170154746553823167171013720328333755008000000, 8701056, [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row225_valid : row225.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] ∧ value [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 170154746553823167171013720328333755008000000 ∧ score [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 8701056
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 170154746553823167171013720328333755008000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row226 : Row := ⟨340309493107646334342027440656667510016000000, 9360672, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2]⟩
theorem row226_valid : row226.Valid := by
  change Admissible [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] ∧ value [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 340309493107646334342027440656667510016000000 ∧ score [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 9360672
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 2] = 340309493107646334342027440656667510016000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row227 : Row := ⟨811507252795156643430988512335130216192000000, 10531296, [14, 9, 6, 5, 4, 3, 3, 3, 3, 3, 3]⟩
theorem row227_valid : row227.Valid := by
  change Admissible [14, 9, 6, 5, 4, 3, 3, 3, 3, 3, 3] ∧ value [14, 9, 6, 5, 4, 3, 3, 3, 3, 3, 3] = 811507252795156643430988512335130216192000000 ∧ score [14, 9, 6, 5, 4, 3, 3, 3, 3, 3, 3] = 10531296
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 3, 3, 3, 3, 3, 3] = 811507252795156643430988512335130216192000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row228 : Row := ⟨1507084898048148052086121522908098972928000000, 11170464, [14, 9, 6, 4, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row228_valid : row228.Valid := by
  change Admissible [14, 9, 6, 4, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 6, 4, 4, 4, 3, 3, 3, 3, 3] = 1507084898048148052086121522908098972928000000 ∧ score [14, 9, 6, 4, 4, 4, 3, 3, 3, 3, 3] = 11170464
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 4, 4, 4, 3, 3, 3, 3, 3] = 1507084898048148052086121522908098972928000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row229 : Row := ⟨2109918857267407272920570132071338562099200000, 11664736, [14, 9, 5, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row229_valid : row229.Valid := by
  change Admissible [14, 9, 5, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 5, 5, 4, 4, 3, 3, 3, 3, 3] = 2109918857267407272920570132071338562099200000 ∧ score [14, 9, 5, 5, 4, 4, 3, 3, 3, 3, 3] = 11664736
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 5, 5, 4, 4, 3, 3, 3, 3, 3] = 2109918857267407272920570132071338562099200000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row230 : Row := ⟨3516531428779012121534283553452230936832000000, 12401952, [14, 8, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row230_valid : row230.Valid := by
  change Admissible [14, 8, 6, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 8, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 3516531428779012121534283553452230936832000000 ∧ score [14, 8, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 12401952
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 3516531428779012121534283553452230936832000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row231 : Row := ⟨5274797143168518182301425330178346405248000000, 12973536, [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row231_valid : row231.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 5274797143168518182301425330178346405248000000 ∧ score [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 12973536
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 5274797143168518182301425330178346405248000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row232 : Row := ⟨10549594286337036364602850660356692810496000000, 13960032, [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row232_valid : row232.Valid := by
  change Admissible [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 10549594286337036364602850660356692810496000000 ∧ score [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 13960032
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 10549594286337036364602850660356692810496000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row233 : Row := ⟨21099188572674072729205701320713385620992000000, 14963712, [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row233_valid : row233.Valid := by
  change Admissible [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 21099188572674072729205701320713385620992000000 ∧ score [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 14963712
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [15, 9, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 21099188572674072729205701320713385620992000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row234 : Row := ⟨31648782859011109093808551981070078431488000000, 15490632, [14, 10, 6, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row234_valid : row234.Valid := by
  change Admissible [14, 10, 6, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 10, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 31648782859011109093808551981070078431488000000 ∧ score [14, 10, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 15490632
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 10, 6, 5, 4, 4, 3, 3, 3, 3, 3] = 31648782859011109093808551981070078431488000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row235 : Row := ⟨52747971431685181823014253301783464052480000000, 16289664, [14, 9, 7, 5, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row235_valid : row235.Valid := by
  change Admissible [14, 9, 7, 5, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 7, 5, 4, 4, 3, 3, 3, 3, 3] = 52747971431685181823014253301783464052480000000 ∧ score [14, 9, 7, 5, 4, 4, 3, 3, 3, 3, 3] = 16289664
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 7, 5, 4, 4, 3, 3, 3, 3, 3] = 52747971431685181823014253301783464052480000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row236 : Row := ⟨59781034289243206066082820408687925926144000000, 16425984, [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row236_valid : row236.Valid := by
  change Admissible [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3] ∧ value [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3] = 59781034289243206066082820408687925926144000000 ∧ score [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3] = 16425984
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 8, 6, 5, 4, 4, 4, 3, 3, 3, 3] = 59781034289243206066082820408687925926144000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row237 : Row := ⟨73847160004359254552219954622496849673472000000, 16703856, [14, 9, 6, 6, 4, 4, 3, 3, 3, 3, 3]⟩
theorem row237_valid : row237.Valid := by
  change Admissible [14, 9, 6, 6, 4, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 6, 6, 4, 4, 3, 3, 3, 3, 3] = 73847160004359254552219954622496849673472000000 ∧ score [14, 9, 6, 6, 4, 4, 3, 3, 3, 3, 3] = 16703856
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 6, 4, 4, 3, 3, 3, 3, 3] = 73847160004359254552219954622496849673472000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row238 : Row := ⟨89671551433864809099124230613031888889216000000, 17186112, [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3]⟩
theorem row238_valid : row238.Valid := by
  change Admissible [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3] ∧ value [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3] = 89671551433864809099124230613031888889216000000 ∧ score [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3] = 17186112
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [13, 9, 6, 5, 4, 4, 4, 3, 3, 3, 3] = 89671551433864809099124230613031888889216000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

def row239 : Row := ⟨116045537149707400010631357263923620915456000000, 17434512, [14, 9, 6, 5, 5, 4, 3, 3, 3, 3, 3]⟩
theorem row239_valid : row239.Valid := by
  change Admissible [14, 9, 6, 5, 5, 4, 3, 3, 3, 3, 3] ∧ value [14, 9, 6, 5, 5, 4, 3, 3, 3, 3, 3] = 116045537149707400010631357263923620915456000000 ∧ score [14, 9, 6, 5, 5, 4, 3, 3, 3, 3, 3] = 17434512
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  change valueFrom 0 [14, 9, 6, 5, 5, 4, 3, 3, 3, 3, 3] = 116045537149707400010631357263923620915456000000
  rw [valueFrom_cached 0 _ (by decide)]
  decide +kernel

end A379773.FiniteBank
