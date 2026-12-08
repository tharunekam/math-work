function fastEnumerateHalf(span,rank,caps,visitMask,settings={}) {
 if(span>53)throw Error("unrepresentable board");const loN=Math.min(32,span),hiN=Math.max(0,span-32);
 const fullLow=loN===32?-1:(1<<loN)-1,fullHigh=(1<<hiN)-1;
 const prefixWidth = settings.prefixWidth ?? 0;
 const prefixBits = settings.prefixBits ?? 0;
 if(prefixWidth > 30 || prefixWidth > span || prefixBits < 0 || prefixBits >= 2**prefixWidth) throw Error("bad enumeration prefix");
 const powLo=Array.from({length:span},(_,i)=>i<32?1<<i:0),powHi=Array.from({length:span},(_,i)=>i>=32?1<<(i-32):0);
 const rules=Array.from({length:span},(_,i)=>{
   const list=[];for(let d=1;2*d<=i&&i+d<span;d++)list.push([powLo[i-d]|powLo[i-2*d],powHi[i-d]|powHi[i-2*d],powLo[i+d],powHi[i+d]]);
   return list;
 });
 const tileWidth=settings.tileWidth??15,mask=(1<<tileWidth)-1;
 const tile=new Uint8Array(1<<tileWidth);
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
 for(let x=1;x<tile.length;x++){let fallback=0;for(let d=1;3*d<tileWidth;d++){const z=x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d));if(z){let t=z&-z;fallback=Math.max(tile[x^t],tile[x^(t<<d)],tile[x^(t<<(2*d))],tile[x^(t<<(3*d))]);break;}}tile[x]=fallback||pop(x);}
 const pieces=[];for(const start of settings.offsets??[0,5,10]){const parts=[];let i=0;if(start>0){parts.push([0,(1<<start)-1]);i=start;}for(;i<span;i+=tileWidth)parts.push([i,mask]);pieces.push(parts);}
 function slice(lo,hi,i){if(i===0)return lo;if(i<32)return (lo>>>i)|(hi<<(32-i));return hi>>>(i-32);}
 function search(need,a,b,lo,hi) {
   states++;
   if((prefixBits & ~lo & ~a) !== 0) return;
   if(!need){if((lo & (2**prefixWidth-1)) !== prefixBits) return;visitMask((lo>>>0)+(hi>>>0)*2**32);count++;return;}
   if(!(a||b))return;
   const i=a?31-Math.clz32(a&-a):63-Math.clz32(b&-b);
   if(caps[span-i]<need||pop(a)+pop(b)<need)return;
   for(const group of pieces){let bound=0;for(const [j,m] of group)bound+=tile[slice(a,b,j)&m];if(bound<need)return;}
   a&=~powLo[i];b&=~powHi[i];
   if(i >= prefixWidth || !(prefixBits & powLo[i])) search(need,a,b,lo,hi);
   if(i < prefixWidth && !(prefixBits & powLo[i])) return;
   for(const [l,h,bl,bh] of rules[i])if((lo&l)===l&&(hi&h)===h){a&=~bl;b&=~bh;}
   search(need-1,a,b,lo|powLo[i],hi|powHi[i]);
 }
 let states=0,count=0;search(rank,fullLow,fullHigh,0,0);return{span,rank,states,count,tile_width:tileWidth,offsets:settings.offsets??[0,5,10]};
}


function makeRightSearch(caps) {
 const off=45;const blocked=Array.from({length:45},(_,i)=>{const p=i+45,z=[];for(let d=p-44;3*d<=p;d++){let l=0,h=0;for(let t=1;t<=3;t++){const j=p-t*d;if(j<32)l|=1<<j;else h|=1<<(j-32);}z.push([l,h]);}return z;});
 const rules=Array.from({length:90},(_,i)=>{let a=[];for(let d=1;2*d<=i&&i+d<90;d++){const j=i+d-45;a.push([i-d,i-2*d,j<32?~(1<<j):-1,j>=32?~(1<<(j-32)):-1]);}return a;});
 const tileWidth=15,tile=new Uint8Array(1<<tileWidth);function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
 for(let x=1;x<tile.length;x++){let best=0;for(let d=1;3*d<tileWidth;d++){const z=x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d));if(z){const b=z&-z;best=Math.max(tile[x^b],tile[x^(b<<d)],tile[x^(b<<(2*d))],tile[x^(b<<(3*d))]);break;}}tile[x]=best||pop(x);}
 const active=new Uint8Array(90),mask=(1<<tileWidth)-1;
 function judge(word,need){const left=word|0,high=Math.floor(word/2**32);for(let i=0;i<32;i++)active[i]=(left>>>i)&1;for(let i=32;i<45;i++)active[i]=(high>>>(i-32))&1;
 let low=-1,head=8191;for(let i=0;i<22;i++){const b=blocked[i];for(let t=0;t<b.length;t++){const z=b[t];if((left&z[0])===z[0]&&(high&z[1])===z[1]){low&=~(1<<i);break;}}}
 let states=0;function search(n,a,b){states++;if(!n)return true;if(!(a||b))return false;const i=a?31-Math.clz32(a&-a):63-Math.clz32(b&-b);if(caps[45-i]<n||pop(a)+pop(b)<n)return false;
 if(tile[a&mask]+tile[(a>>>15)&mask]+tile[((a>>>30)|(b<<2))&mask]<n)return false;
 if(tile[a&31]+tile[(a>>>5)&mask]+tile[((a>>>20)|(b<<12))&mask]+tile[b>>>3]<n)return false;
 if(tile[a&1023]+tile[(a>>>10)&mask]+tile[((a>>>25)|(b<<7))&mask]+tile[b>>>8]<n)return false;
 if(i<32)a&=~(1<<i);else b&=~(1<<(i-32));if(search(n,a,b))return true;const p=i+45;let aa=a,bb=b;const q=rules[p];for(let t=0;t<q.length;t++){const z=q[t];if(active[z[0]]&&active[z[1]]){aa&=z[2];bb&=z[3];}}active[p]=1;const found=search(n-1,aa,bb);active[p]=0;return found;}
 const feasible=search(need,low,head);return {feasible,states};
 }return judge;
}

const fs = require("node:fs");
const path = require("node:path");
const prefix = Number(process.argv[2]);
if (!Number.isInteger(prefix) || prefix < 0 || prefix > 63) throw Error("pass a six-bit prefix from 0 through 63");
const caps = JSON.parse(fs.readFileSync(path.join(__dirname, "interval-capacities-through-45.json"), "utf8")).rows.map(row => row.cap);
const solve = makeRightSearch(caps);
const result = {prefix, left_rank: 21, right_rank_excluded: 20, boards: 0, right_states: 0, root_closures: 0, max_states: 0};
const enumeration = fastEnumerateHalf(45, 21, caps, word => {
  const test = solve(word, 20);
  if (test.feasible) throw Error("counterexample with left mask " + word);
  result.boards++;
  result.right_states += test.states;
  result.root_closures += Number(test.states === 1);
  if (test.states > result.max_states) {
    result.max_states = test.states;
    result.heaviest = word;
  }
}, {prefixWidth: 6, prefixBits: prefix});
result.left_states = enumeration.states;
console.log(JSON.stringify(result));
