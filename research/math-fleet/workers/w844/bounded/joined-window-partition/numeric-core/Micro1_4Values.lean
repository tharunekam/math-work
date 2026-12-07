module
public import SparseMaskValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
namespace Micro1_4
def primes0 : List Nat := [1181,1187,1193,1201,1213,1217]

def r1 := rough4 - removedBits 6 0x26084bd096212a4251849d

def m1 := mask1_4 - removedBits 41 0x7f7df579d2839ef7207dbfdb52b352e11ac02b78dacb0d8aaa45943725c549a58ce3181a27a44438360f6cdc95b82e68dcc6dd7ee2eb955e8a8414671d68351057948ac8e1a1950195c1a301ba

def primes1 : List Nat := [1223,1229,1231,1237,1249,1259]

def r2 := r1 - removedBits 6 0x27584e109aa133c26684c7

def m2 := m1 - removedBits 38 0x3d28794ae9cdc8f780bee43d513a5db3b96679c5237f72d2d58cfab273016516405476fee56d8eaacc54fec99011ab217341887960cb117d92562480c7f58dea1a3025c822e00fd

def primes2 : List Nat := [1277,1279,1283,1289,1291,1297]

def r3 := r2 - removedBits 6 0x288850b0a12140c27f84fd

def m3 := m2 - removedBits 53 0x794deea7d83b9747248e1fdb4235faebeccdb78c9f0295dffb9b567dec88d8fcaf51501a96451559b7f361a62b4b0093e7180e272bfed7d48f565d753acf6e18d2499adae5c5a24af85507a81543b67fb4faf991e2f0455848a98f241ad82ea43a08187

def primes3 : List Nat := [1301,1303,1307,1319,1321,1327]

def r4 := r3 - removedBits 6 0x29785290a4e146c28b8515

def m4 := m3 - removedBits 47 0x1fb1fe3979b0f0fddbb7a21f369dc29b2df535e9f1cf6d90ab1e3603dbab16802aa6cf2a95f723ea44e44dc7d88f271c87b66d6caec9b98202eb15886a96136e20cb40447c90f091c8a2fde59f49f20dc51a1e2ed8384000a

def primes4 : List Nat := [1361,1367,1373,1381,1399,1409]

def r5 := r4 - removedBits 6 0x2c085770aca15742ab8551

def m5 := m4 - removedBits 44 0xffcdf09fbd37423e24bbe075d26b91cb6b924f1255f1ca85d4fd6838d01f9d6f2cce1203b04678ecd91845b03a5e32ab551d8223640167a58d53191531ec4e6494d1231214a384c46f8783070408d411600b2

def primes5 : List Nat := [1423,1427,1429,1433,1439,1447]

def r6 := r5 - removedBits 6 0x2d3859f0b3216542c9858f

def m6 := m5 - removedBits 34 0x3cbc7858e773cdf770d6817c5b98acb1325d19aeb15bfa8f3d1c3a357318260c46998ca303ca0613b836b48c11555c2aa63f0c7da0cf6945c1d8e3aec49a039d

def primes6 : List Nat := [1451,1453,1459,1471,1481,1483]

def r7 := r6 - removedBits 6 0x2e585c90b7e16cc2d685ab

def m7 := m6

def primes7 : List Nat := [1487,1489,1493,1499,1511,1523]
end Micro1_4
end W844MiddleSlice4_1.RowCertificate
