function cycle(mod,seed,limit){
  let a=seed[0]%mod,b=seed[1]%mod,rows=[];
  for(let j=1;j<=limit;j++){
    rows.push(a);
    [a,b]=[b,(2114*b-a+1472+mod)%mod];
    if(a===seed[0]%mod && b===seed[1]%mod)return rows;
  }
  return null;
}
function buildMasks(width,mods){
  let rows=[];
  for(const p of mods){
    let pair=[[4,9932],[47,100831]].map(z=>cycle(p,z,width));
    if(pair.some(z=>!z||width%z.length!==0))continue;
    let sq=new Uint8Array(p);
    for(let i=0;i<p;i++)sq[i*i%p]=1;
    const k=Math.ceil(width/32),mask=new Uint32Array(2*k*p);
    for(let s=0;s<2;s++){
      const F=pair[s].map(t=>[(12*t+7)%p,(12*t*t+19*t+8)%p]);
      for(let x=0;x<p;x++){
        let a=(1+x)%p;
        let allowed=F.map(([b,c])=>sq[((a*((b*x+1)%p)%p)*((c*x+1)%p))%p]);
        let ptr=(s*k)+x*2*k;
        for(let j=0;j<width;j++)if(allowed[j%F.length])mask[ptr+(j>>>5)]|=1<<(j%32);
      }
    }
    rows.push({p,k,mask});
  }
  return rows;
}
function possible60(x,rows){
  let u=-1,v=0xfffffff,w=-1,y=0xfffffff;
  for(const {p,mask} of rows){
    let z=4*(x%p);u&=mask[z];v&=mask[z+1];w&=mask[z+2];y&=mask[z+3];
    if(!(u|v|w|y))return false;
  }
  return true;
}
function prepared(width,mods){
  return mods.map(p=>{
    const pair=[[4,9932],[47,100831]].map(z=>cycle(p,z,width));
    if(pair.some(z=>!z||width%z.length!==0))return null;
    const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;
    return {p,sq,pair:pair.map(ts=>ts.map(t=>[(12*t+7)%p,(12*t*t+19*t+8)%p]))};
  }).filter(Boolean);
}
function residues(x,width,pre){
  let mask=pre.map(({p,sq,pair})=>{
    const v=x%p;
    return pair.map(ts=>ts.map(([b,c])=>sq[((1+v)*((1+b*v)%p)%p)*((1+c*v)%p)%p]));
  });
  return [0,1].map(f=>Array.from({length:width},(_,n)=>n).filter(n=>mask.every(s=>s[f][n%s[f].length])));
}

const lower = Number(process.argv[2] ?? 1000001);
const upper = Number(process.argv[3] ?? 100000000);
if (!Number.isSafeInteger(lower) || !Number.isSafeInteger(upper) ||
    lower < 1 || upper > 100000000 || lower > upper) {
  throw new Error("Expected inclusive input bounds between 1 and 100000000.");
}
const moduli = [8,16,23,9,47,2113,32,151,433,10321,19,25,31,41,59,89,331,2069,2161,4801,8599,12479,74099,17,64,79,97,191,1153,27,37,71,179,181,577,719,863,1439,3169,5039,6659,19079,19801,48239,59833,13,29,49,139,251,281,379,419,421,631,839,883,1049,1259,2017,3359,6719,7643,10079,16519,28979,76103];
const prefixMasks = buildMasks(60,moduli);
const allPeriods = prepared(2520,moduli);
const survivors = [];
let prefixSurvivors = 0;
for (let x = lower; x <= upper; x++) {
  if (possible60(x,prefixMasks)) {
    prefixSurvivors++;
    const classes = residues(x,2520,allPeriods);
    if (classes[0].length || classes[1].length) survivors.push([x,classes]);
  }
}
console.log(JSON.stringify({lower,upper,prefixSurvivors,survivors},null,2));
