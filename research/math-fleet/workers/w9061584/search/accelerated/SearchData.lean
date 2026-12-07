import Mathlib

namespace W9061584.Search

/-- Fixed branch primes. The evaluator rejects a proof attempt that exhausts this table. -/
structure PrimeTableData where
  size : ℕ

def primes : PrimeTableData := ⟨901⟩

def primeLookupWord (j : ℕ) : ℕ :=
  if j = 0 then 0x1a80bc056029012807c03a017009804401a00b0038014006002 else
  if j = 1 then 0x4181fc0e206d035819c0ca06102c814c09e049023810c07a03b else
  if j < 29 then
    if j < 15 then
      if j < 8 then
        if j < 5 then
          if j < 3 then
            0x6f834c18e0c506082fc16a0b3056829c14609d04b8254116089
          else
            if j < 4 then
              0x9b84cc24a11b08c845421e10d08384041f60f107783a41ca0e3
            else
              0xcc864431a1850bf85ec2ea16f0b385842ba15b0a8852c27a139
        else
          if j < 6 then
            0xfb87cc3d61e70ef874c39e1cd0e487043761b70d886bc34a1a3
          else
            if j < 7 then
              0x132897c4b2257128892c48223b11c88cc45a22310e882c4121fd
            else
              0x1678b1457a2b31558a945422951498a3450e28314089dc4d6269
      else
        if j < 11 then
          if j < 9 then
            0x19d8cdc66a32b1948c746263051808be45ea2ef1738b8c5ba2d7
          else
            if j < 10 then
              0x1d68ea47423971c78e2c6ee3731b88db46be35b1ac8d5468e33d
            else
              0x20c903c8124071fe8fec7ea3f11f28f7c7ae3d11e58f1c7723b3
        else
          if j < 13 then
            if j < 12 then
              0x24592048fe46923191748aa44f224911488643f216909c84a41b
            else
              0x28193fc9fa4eb270935499e4cd263930497a4b1254928c93a493
          else
            if j < 14 then
              0x2c79604aee5652ae955caa252f294949ca3651728a9444a16509
            else
              0x2f3976cbaa5d12e7972cb925bf2d996b4b565a72cf9664b2a593
    else
      if j < 22 then
        if j < 18 then
          if j < 16 then
            0x3299934c9264732098f4c5e62b311987cc2e611306981cbf65f3
          else
            if j < 17 then
              0x3699b34d8a6bb35c9ab4d466a134e9a14d0667f33c9994cb6655
            else
              0x3aa9d44e9e74b3a29cdce4e71f3899c24dfa6fb37b9bc4dbe6d9
        else
          if j < 20 then
            if j < 19 then
              0x3e99f3cf9a7c93e19eecf6a79f3ce9e34f167793b99db4ec2757
            else
              0x428a10507e833414a09d04682140aa03d00a7f73f69facfc27db
          else
            if j < 21 then
              0x46da32d1868bf45ea2b514a89f44da20d0e286942fa1750b2853
            else
              0x4a4a50d26a92f495a49524691d483a4151f28f5477a3a51c28dd
      else
        if j < 25 then
          if j < 23 then
            0x4e3a6b53529a34cda63d3129854bba5c52d695f4aca55529e94d
          else
            if j < 24 then
              0x530a95d492a3d51ca8c5442a1f509a7f53ee9f54f7a7ad3c69d9
            else
              0x55aaaad552a9f54caa5d526a8b542aa054fea7b53aa9bd4cea63
        else
          if j < 27 then
            if j < 26 then
              0x596aca5646b1b58aac45606af3578abb55ceae556cab3d582abd
            else
              0x5e1aee576eb9b5ccae4d71ab895bdadbd6cab5d5abad4568eb3f
          else
            if j < 28 then
              0x62fb16d882c31617b095822c0b603afed7eabe95f0af7579ebcb
            else
              0x672b38d98ecbb65cb2d5966c9d64ab245912c8363bb1cd8dac61
  else
    if j < 43 then
      if j < 36 then
        if j < 32 then
          if j < 30 then
            0x6aab53da7ed3d696b4ada42d1f689b43da06d0167db3dd9e2ceb
          else
            if j < 31 then
              0x6eab74db9adc96e3b6f5b6edab6d1b635b16d876c2b605af2d69
            else
              0x72bb92dc76e35717b89dc42e1d70bb825bfedfd6f9b79dbcaddb
        else
          if j < 34 then
            if j < 33 then
              0x76abb45d86eb975bbac5d36e95747ba1dcfae75738b9adcbae59
            else
              0x7a9bd3de9af477a1bcc5e52f2578bbc35e16f0777cbbbdddaedb
          else
            if j < 35 then
              0x7ecbf4dfa2fbb7dabecdf5afa77d1be85f2af7f7b5bd9deb6f59
            else
              0x839c1a60a303f81ec0e6057025810c07e01f0037febfedfdefe9
      else
        if j < 39 then
          if j < 37 then
            0x878c39e1930c185dc2c615f0a5851c276127091843c2160f7079
          else
            if j < 38 then
              0x8c0c5be2d31638afc56628f14589cc4b624f115885c4161fb0f3
            else
              0x906c7ee3eb1ef8f3c75e3a31c58e1c6ae34f1a58d0c66e31b183
        else
          if j < 41 then
            if j < 40 then
              0x947c9f64f3273938c97e4a7247920c8de46322b914c88e43f21d
            else
              0x996cc9e63330d983cbf65bf2d1966cb0657f2b995acace55f297
          else
            if j < 42 then
              0x9c9ce467173879c0cdee6db3699b3cd766af34f9a4cd16687337
            else
              0xa17d0868373ff9fccfce7db3eb9efcf667ab3c39ddcebe73f39d
    else
      if j < 50 then
        if j < 46 then
          if j < 44 then
            0xa5ed2de9634a1a4fd26691b475a38d1be8d7459a26d116877433
          else
            if j < 45 then
              0xaa1d506a7b537a95d4a6a4b51fa8bd446a17505a73d38e9ab4cb
            else
              0xae2d706b775b5acdd65eb2358fac1d5feafb56bab3d596abf549
        else
          if j < 48 then
            if j < 47 then
              0xb27d916c7b639b19d896c37619b0ad84ec1f609b03d7debaf5cd
            else
              0xb6cdb4ed9f6c3b5edad6d5f6a9b4fda5ed27675b37d9b6cd3655
          else
            if j < 49 then
              0xbbbdd8eebb741b99dc9ee4770fb84dbe6def6edb75db96dc36db
            else
              0xbfadfcefd37e1beadf2ef937bfbdcdecef4b79fbcdde56f1b77b
      else
        if j < 53 then
          if j < 51 then
            0xc3fe1f70ef871c33e15709b849c21e0ef06f835c0ee04f00f7ff
          else
            if j < 52 then
              0xc75e3971bf8d9c6be34718f8c1c5ce2cf15b8a7c4ee26f11f885
            else
              0xcd1e66732f993cc0e5e72b7951ca4e517267931c8de4571fb8f5
        else
          if j < 55 then
            if j < 54 then
              0xd16e88f443a17d08e8174079fdcf6e76f39f9c7cdae6c73579a9
            else
              0xd58eab7557aa7d49ea2750fa7dd3de9af4d3a51d26e8ff46ba2f
          else
            if j < 56 then
              0xd9decdf663b2fd92ec8f60baffd7debcf5c7ad7d6aeb3f593ab9
            else
              0x1b59daaed3f68fb41

def goals : List ℕ := [2,6,14,18,22,26,34,38,42,46,54,58,62]

def cores : ℕ → List ℕ
  | 14 => [11, 13]
  | 18 => [17, 77]
  | 22 => [7, 13, 19]
  | 26 => [13, 17, 23, 133]
  | 34 => [7, 11, 31, 221]
  | 38 => [7, 11, 29, 37]
  | 42 => [11, 13, 29, 41, 119, 161, 217, 437]
  | 46 => [7, 11, 19, 37, 43, 299, 377, 493]
  | 54 => [11, 17, 23, 41, 53, 91, 133, 203, 259, 301, 329, 377, 403, 481, 589]
  | 58 => [7, 19, 31, 143, 187, 221, 407, 473, 493, 517, 533, 629, 697]
  | 62 => [13, 23, 31, 49, 53, 59, 61, 77, 119, 133, 187, 203, 209, 259, 287, 301, 319, 451, 517, 697, 817]
  | _ => []

end W9061584.Search
