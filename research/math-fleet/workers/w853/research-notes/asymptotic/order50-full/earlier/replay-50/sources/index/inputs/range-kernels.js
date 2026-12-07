const fs=require("fs");
function check(v,t){if(!v)throw Error(t);}
const data=require("./inputs-58-60.json"),lo=data.records[0].order,hi=data.records.at(-1).order;
const schur=require("./centered-schur-inputs").verify(lo,hi,18);
check(schur.unit===1000000000&&schur.upper.length>=19&&schur.centered.length>=18,"Schur data");
const moment=data.schatten.powers,up4=Number((BigInt(moment[3][1])+99999999n)/100000000n);
const raw=[145,180,350,480].map(z=>require("./discrete-assignment-raw-second").verify(lo,hi,z,1000,1000).upper[0]);
const old=[467,488,633,801];let wick=fs.readFileSync("mixed-interface-wick.js","utf8").replace(/const naturalMoments=\[[^\]]*\], centeredPowers=\[[^\]]*\];/,"const naturalMoments="+JSON.stringify(schur.upper)+", centeredPowers="+JSON.stringify(schur.centered)+";").replaceAll("q(6535,100000)","q("+up4+",100000)");check(wick.includes("const naturalMoments="+JSON.stringify(schur.upper))&&wick.includes("q("+up4+",100000)"),"Wick installation");
fs.writeFileSync("mixed-interface-wick-current.js",wick);
function migrate(text){for(let j=0;j<4;j++){text=text.replaceAll("q("+old[j]+",1000)","q("+raw[j]+",1000)").replaceAll('q(".'+old[j]+'")','q(".'+raw[j]+'")');}return text;}
const small=fs.readFileSync("small-58-60.js","utf8").replace('require("./mixed-interface-wick")','require("./mixed-interface-wick-current")');fs.writeFileSync("small-58-60.js",small);
fs.writeFileSync("certified-raw-tiers.json",JSON.stringify({z:[145,180,350,480],upper:raw}));
const approx=fs.readFileSync("natural-schatten-tangents.js","utf8").split('const U=')[0],approximate=new Function(approx+';return approximate')();
const profiles=[];for(let n=lo;n<=hi;n++){const a=approximate(n),N=BigInt(n),den=N*N*10n**18n,rows=a.map((x,i)=>a.map((y,j)=>x*y*BigInt(Math.abs(i-j)))),sum=rows.map(v=>v.reduce((x,y)=>x+y)),min=sum.reduce((x,y)=>x<y?x:y),max=sum.reduce((x,y)=>x>y?x:y);
let overlap=den*2n;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const o=rows[i].reduce((x,v,k)=>x+(v<rows[j][k]?v:rows[j][k]),0n);if(o<overlap)overlap=o;}
const F=1000001n,G=1000000n;check(min*100000000n>=den*99999999n&&max*100000000n<=den*100000001n,"raw residual "+n);check(overlap*G*G*100n>=den*F*F*38n,"natural overlap "+n);
// B >= 0.38 and R <= 100000001/99999999 in the raw normalization. Oscillation bound X <= R B/(1−R(1−B)).
const xnum=100000001n*38n,xden=99999999n*100n-100000001n*62n;check(100000001n*xnum*G*G<=100000000n*xden*F*F&&xnum*100000000n*G*G<=99999999n*xden*F*F,"true scale enclosure");profiles.push({n,minimumRowScaled:String(min),maximumRowScaled:String(max),minimumPairOverlap:String(overlap),denominator:String(den)});}
const source=fs.readFileSync("small-58-60.js","utf8"),expectedSigma=Math.ceil(moment[1][1]/100000000);check(source.includes("sig=q("+expectedSigma+",100000)")&&BigInt(expectedSigma)*100000000n>=BigInt(moment[1][1]),"small covariance");check(10000000000n*(200000n+BigInt(Math.floor(moment[1][0]/100000000)))>1932n*BigInt(require("../../arithmetic/natural-normalized-21-169.json").rows.filter(r=>r.order>=lo&&r.order<=hi).reduce((v,r)=>v>r.normalizedUpper?v:r.normalizedUpper,"0")),"paired curvature");
module.exports={raw,old,schur,profiles,up4,migrate};if(require.main===module)console.log(JSON.stringify({raw,schur,profiles,up4}));
