// Second exact comparison using the archived directed enclosures.
// Input receipt blob 1c0f03686fe35feb956dfa6e55ac51ba9cd873bf, source blob 14edfa27d3d22225e6537329c73b1e4c349cb540.
const S=10n**18n;
const rows=[
  {
    "a": "1044/10000",
    "b": "5948/10000",
    "c": "4473/10000",
    "eta_scaled": "100000000000000",
    "scale": "1000000000000000000",
    "K": "80000",
    "J": "400000",
    "f_lower_scaled": "996918365953612521",
    "I1_upper_scaled": "1341795977957827745",
    "I2_upper_scaled": "289727847459255862",
    "weighted_margin_lower_scaled": "523798325726134",
    "pass": true
  },
  {
    "a": "1045/10000",
    "b": "5947/10000",
    "c": "4472/10000",
    "eta_scaled": "100000000000000",
    "scale": "1000000000000000000",
    "K": "80000",
    "J": "400000",
    "f_lower_scaled": "996881840204911947",
    "I1_upper_scaled": "1341447529306832887",
    "I2_upper_scaled": "289801816654658690",
    "weighted_margin_lower_scaled": "174856586787032",
    "pass": true
  },
  {
    "a": "1046/10000",
    "b": "5946/10000",
    "c": "4471/10000",
    "eta_scaled": "100000000000000",
    "scale": "1000000000000000000",
    "K": "80000",
    "J": "400000",
    "f_lower_scaled": "996844902679871798",
    "I1_upper_scaled": "1341100355143279159",
    "I2_upper_scaled": "289876105043866064",
    "weighted_margin_lower_scaled": "-176500857768714",
    "pass": false
  }
];
const result=rows.map(r=>{const b=BigInt(r.b.split("/")[0]),f=BigInt(r.f_lower_scaled),I1=BigInt(r.I1_upper_scaled),I2=BigInt(r.I2_upper_scaled),eta=S/100000n;const margin=(f-eta)*(5n*b-20001n)/b-I1-I2-eta;return{a:r.a,b:r.b,c:r.c,eta_scaled:String(eta),weighted_margin_lower_scaled:String(margin),pass:margin>0n}});
if(!result[2].pass)throw Error("required positive slack");
console.log(JSON.stringify(result,null,2));
