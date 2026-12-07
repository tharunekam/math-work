const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
function pop(n){n-=n>>>1&0x55555555;n=(n&0x33333333)+(n>>>2&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function clean(n,w){for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))return false;return true;}
function legal(n){let groups=Array.from({length:n+1},()=>[]);for(let w=0;w<2**n;w++)if(clean(n,w))groups[pop(w)].push(w);return groups;}

function rows(n,need){
 const out=[];let nodes=0;
 function fill(left,j,w,used){nodes++;
  if(!left){if(used===need)out.push(w);return;}
  if(need<used||used+left<need)return;
  fill(left-1,j+1,w,used);
  const next=w|1<<j;if(clean(n,next))fill(left-1,j+1,next,used+1);}
 fill(n,0,0,0);return {out,nodes};
}
function directMatrix(catalogue){
 const results=[], actual=[], cache=new Map();
 function get(n,k){let key=n*32+k;if(!cache.has(key))cache.set(key,rows(n,k));return cache.get(key);}
 for(const [n,cap] of [[23,14],[22,13]])for(let i=cap+1;i<=n;i++)if(get(n,i).out.length)throw Error('broken capacity');
 for(const [a,b,f] of [[10,13,1],[11,12,1],[12,11,0],[13,10,0],[14,9,0]]){
 const n=f?23:22,m=f?22:23,xs=get(m,f?b:a),ys=get(n,f?a:b),cnt=ys.out.length,chunks=Math.ceil(cnt/32);
 const c=Array.from({length:n},()=>new Uint32Array(chunks));for(let y=0;y<cnt;y++)for(let z=ys.out[y];z;z&=z-1)c[31-Math.clz32(z&-z)][y>>>5]|=1<<(y&31);
 function pack(v,l,r){if(r-l===1)return BigInt(v[l]);let k=(l+r)>>1;return pack(v,l,k)|(pack(v,k,r)<<BigInt(32*(k-l)));}
 const cols=c.map(z=>pack(z,0,chunks)),one=(1n<<BigInt(cnt))-1n;
 const rules=[];for(let i=0;i<45;i++)for(let d=1;d<=14;d+=2)if(i+3*d<45){let guard=0,blocked=one;for(let j=0;j<4;j++){let p=i+j*d;if(p%2===f)guard|=1<<(p>>1);else blocked&=cols[p>>1];}rules.push([guard,blocked]);}
 let gateTests=0,applied=0,hits=0;for(const x of xs.out){let live=one;for(const [g,blocked] of rules){if(live===0n)break;gateTests++;
 if((x&g)===g){live^=live&blocked;applied++;}}
 while(live){let low=live&-live;live^=low;let j=low.toString(2).length-1, v=ys.out[j],z=0;
 for(let t=0;t<45;t++)if((t%2===f?x:v)>>(t>>1)&1)z+=2**t;
 if(!catalogue.has(z))throw Error('unlisted word '+z);actual.push(z);hits++;}}
 results.push({a,b,fixedParity:f,rows:xs.out.length,columns:cnt,gateTests,applied,hits});}
 actual.sort((a,b)=>a-b);if(actual.length!==catalogue.size||new Set(actual).size!==catalogue.size)throw Error('incomplete');
 return {results,forestVisits:Array.from(cache.values()).reduce((a,x)=>a+x.nodes,0),words:actual.length};}
function matrixProjection(){
 const modes=[[10,13,1],[11,12,1],[12,11,0],[13,10,0],[14,9,0]], families=[legal(23),legal(22)], table=[], report=[];
 for(const [a,b,f] of modes){const v=1-f, n=23-v, xs=families[f][f?b:a], ys=families[v][f?a:b], size=ys.length,chunks=Math.ceil(size/32), cols=Array.from({length:n},()=>new Uint32Array(chunks));
 for(let j=0;j<size;j++)for(let w=ys[j];w;w&=w-1){let q=31-Math.clz32(w&-w);cols[q][j>>>5]|=1<<(j&31);}
 function big(arr,l,r){if(r-l<2)return BigInt(arr[l]);let k=(l+r)>>>1;return big(arr,l,k)|(big(arr,k,r)<<BigInt(32*(k-l)));}
 const bits=cols.map(col=>big(col,0,chunks)),ones=(1n<<BigInt(size))-1n;
 const tests=new Map();
 for(let d=1;3*d<45;d+=2)for(let i=0;i+3*d<45;i++){const side=[0,0];for(let j=0;j<4;j++){let p=i+j*d;side[p%2]|=1<<(p>>1);}let q=side[v],z=q&-q,u=31-Math.clz32(z),w=31-Math.clz32(q^z);let h=tests.get(side[f]);if(h===undefined)h=ones;tests.set(side[f],h&~(bits[u]&bits[w]));}
 let checks=0,ands=0,numHits=0;
 for(const x of xs){let available=ones;for(const [pair,allowed] of tests){checks++;if((x&pair)!==pair)continue;available&=allowed;ands++;if(available===0n)break;}
 while(available){const bit=available&-available,j=bit.toString(2).length-1;available^=bit;
 let word=0, h=[0,0];h[f]=x;h[v]=ys[j];for(let i=0;i<45;i++)if(h[i%2]>>(i>>1)&1)word+=2**i;table.push(word);numHits++;}}
 report.push({a,b,fixedParity:f,fixedCount:xs.length,variableCount:size,checks,ands,hits:numHits});}
 table.sort((x,y)=>x-y);return{table,report};}
const source = fs.readFileSync(path.resolve(__dirname, '../reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H3.R1.lean'), 'utf8');
const selected = [...source.split('def catalogue : List Nat :=')[1].split('def H1 : Prop')[0].matchAll(/\d+/g)].map(x => Number(x[0]));
const direct = directMatrix(new Set(selected));
const packed = matrixProjection();
assert.deepEqual(packed.table,selected);
const receipt = {direct, grouped:packed.report};
assert.deepEqual(receipt, JSON.parse(fs.readFileSync(path.resolve(__dirname,'packed-counts.json'),'utf8')));
console.log(JSON.stringify(receipt,null,2));
