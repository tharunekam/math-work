"use strict";
const assert = require("node:assert/strict");
const bases=[2,3,5,7,11,13,17], bound=32;
const fourPrimeBound=process.argv.includes('--three-only') ? 0 : 8;
const localPrimes=[7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229];
function table(p) {
  const cubes=new Set();
  for(let i=1;i<p;i++) cubes.add(i*i*i%p);
  const g=Array.from({length:p-2},(_,i)=>i+2).find(x=>!cubes.has(x));
  const labels=new Uint8Array(p);
  for(const u of cubes){labels[u]=0;labels[u*g%p]=1;labels[u*g%p*g%p]=2;}
  return {p:BigInt(p),labels};
}
const tables=localPrimes.map(table);
const powers=bases.map(p=>Array.from({length:bound+1},(_,i)=>BigInt(p)**BigInt(i)));
const cubes=powers.map(row=>row.map(x=>x*x*x));
function enumerate(visit) {
  function selection(indices,start) {
    if(indices.length){
      function signs(k,a,b,ac,bc) {
        if(k===indices.length){if(a<b)visit(a,b,bc-ac);return;}
        const i=indices[k];
        for(let e=1;e<=(indices.length===4?fourPrimeBound:bound);e++){
          const x=powers[i][e], xc=cubes[i][e];
          signs(k+1,a*x,b,ac*xc,bc);
          signs(k+1,a,b*x,ac,bc*xc);
        }
      }
      signs(0,1n,1n,1n,1n);
    }
    if(indices.length===4)return;
    for(let i=start;i<bases.length;i++)selection([...indices,i],i+1);
  }
  selection([],0);
}
function fingerprint(d) {
  let a=2166136261>>>0,b=5381;
  for(let j=0;j<tables.length;j++){
    const {p,labels}=tables[j];let x=d,v=0,r=Number(x%p);
    while(r===0){x/=p;v++;r=Number(x%p);}
    const code=1+3*(v%3)+labels[r];
    a=Math.imul(a^code,16777619)>>>0;
    b=(Math.imul(b,65599)+code)>>>0;
  }
  return [a,b];
}
const bits=1<<23, words=bits/32;
function counter(){return [new Uint32Array(words),new Uint32Array(words),new Uint32Array(words)];}
const counters=[counter(),counter()];
function addCount(t,h){const slot=(h%bits)>>>5,bit=1<<(h%32);if(t[1][slot]&bit)t[2][slot]|=bit;
 if(t[0][slot]&bit)t[1][slot]|=bit;t[0][slot]|=bit;}
function three(t,h){return Boolean(t[2][(h%bits)>>>5]&(1<<(h%32)));}
let total=0;
enumerate((_a,_b,d)=>{const [x,y]=fingerprint(d);addCount(counters[0],x);addCount(counters[1],y);total++;});
const potential=new Map();
let prefilter=0;
enumerate((a,b,d)=>{const [x,y]=fingerprint(d);
 if(!three(counters[0],x)||!three(counters[1],y))return;
 prefilter++;const key=x+"/"+y;
 if(!potential.has(key))potential.set(key,[]);
 potential.get(key).push([a,b,d]);
});
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function cubeRoot(n){
 if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));
 for(;;){const y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y;}
}
function equivalent(d,e){const g=gcd(d,e),u=d/g,v=e/g;
 return cubeRoot(u)**3n===u&&cubeRoot(v)**3n===v;}
const classes=[];
let buckets=0;
for(const group of potential.values()){
 if(group.length<3)continue;buckets++;
 const exact=[];
 for(const row of group){let v=exact.find(s=>equivalent(row[2],s[0][2]));if(!v){v=[];exact.push(v);}v.push(row);}
 for(const v of exact)if(v.length>=3)classes.push(v.map(row=>row.map(String)));
}
classes.sort((a,b)=>BigInt(a[0][2])<BigInt(b[0][2])?-1:1);
const expected=(7*64+21*64**2+35*64**3+35*(2*fourPrimeBound)**4)/2;
assert.equal(total,expected);
console.log(JSON.stringify({bases,bound,fourPrimeBound,localPrimes,primitivePairs:total,prefiltered:prefilter,
 exactFingerprintBucketsWithThree:buckets,tripleClasses:classes},null,2));