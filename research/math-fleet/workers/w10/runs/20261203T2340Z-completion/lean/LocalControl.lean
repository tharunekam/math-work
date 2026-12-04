import LocalCuts
namespace Packing35.LocalTest
open Rup
private def mask0 : List Nat := [0,2,5,6,8,9,10,11,14,15,17,20,25,27,29,32,35,36,37,38,42,47,54,56,64]
private def tree0 : Table := (.fork (.fork (.fork (.fork (.page 11 0x1582e8a49b814e2505080) (.page 14 0x8252a92aa3998c80011008e2a0)) (.fork (.page 13 0xbc400bee6c036b20561aa1d38f) (.page 0 0))) (.fork (.fork (.page 12 0xfa4e2501dd9dd06c8eb1b025) (.page 5 17)) (.fork (.page 13 0xf0cf680041caa01c70e3755a99) (.page 0 0)))) (.fork (.fork (.fork (.page 12 0xa1401488501481b01b725682) (.page 14 0x8e808002002a9e640199a66620)) (.fork (.page 13 0xd10010325e02f007803f141808) (.page 0 0))) (.fork (.fork (.page 13 0x12cc9a45f1b6802803c01e01d) (.page 0 0)) (.fork (.page 14 0x8822188842000800aa0990065f0f) (.page 0 0)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem hit0m0 : localCheck 0 (mask0.map (cornerPoint 0)) tree0 16 0 [] = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem hit0m3 : localCheck 3 (mask0.map (cornerPoint 3)) tree0 16 0 [] = true := by decide +kernel

end Packing35.LocalTest
