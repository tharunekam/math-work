const fs=require('fs'),src=k=>fs.readFileSync(k+'.js','utf8');let cal=src('calibrate-58');
cal=cal.replace('const N=58,U=60;','const N=55,U=57;').replace("for(let n=58;n<=60;n++)","for(let n=55;n<=57;n++)").replace("'[58,60]'","'[55,57]'");
const shifts={"31133":"31136","31139":"31146","6532":"6533","6540":"6538","25550000":"25550000","25588000":"25591000","5870000000000":"6195000000000","161000000000":"177000000000","281712000":"281849000","311390000n":"311440000n","1192950000000n":"1193100000000n","131000000000":"139000000000","127000000000":"134000000000","1404000":"1407000","-3390000000":"-3400000000"};
for(const [a,b] of Object.entries(shifts))cal=cal.replaceAll(a,b);
cal=cal.replace("raw second moment');","raw second moment');").replace("&&BigInt(pair.lagLower)>=-17800000000n","&&BigInt(pair.lagLower)>=-17800000000n");
fs.writeFileSync('calibrate-domain55.js',cal);console.log(JSON.stringify(require('./calibrate-domain55').verify()));
