function sizes(n){const a=new Uint8Array(1<<n);for(let j=1;j<a.length;j++)a[j]=1+a[j&(j-1)];return a;}
function extendMarked(n,R,T,h0,settings,emit){const N=1<<n,F=N-1,pc=sizes(n),iso=R.map(m=>pc[m]),C=x=>x*(x-1)/2,stats={incoming:0,pairs:0,empty:0,unforced:0,oneholes:0};
 const incCost=new Uint16Array(N);for(let m=1;m<N;m++){const b=m&-m;incCost[m]=incCost[m^b]+iso[31-Math.clz32(b)];}const valid=[];
 for(let ix=0;ix<n;ix++)for(let j=ix+1;j<n;j++)valid.push((1<<ix)|(1<<j));
 const parentA=iso.reduce((a,b)=>a+b,0);for(let I=0;I<N;I++){
 const p=pc[I],legal=new Map;for(let k=0;k<=n-p;k++)for(const hn of settings.holes){const e=T.length+C(n)-incCost[I]-C(k)-hn,a=parentA+p+k;if(settings.allow(e,a,k,p,hn,I))legal.set(k+32*hn,e);}if(!legal.size)continue;stats.incoming++;
 const rowsI=R.map((r,j)=>r|((I>>j&1)<<n)),needed=T.filter(t=>{for(let z=t&I;z;z&=z-1){const j=31-Math.clz32(z&-z);if(R[j]&t)return false;}return true;});const rem=F^I;for(let O=rem;;O=(O-1)&rem){const k=pc[O],zero=legal.has(k),one=legal.has(k+32);if(zero||one){stats.pairs++;
 let is=F,uncovered=false;for(const t of needed){const x=t&O;if(x&(x-1))continue;uncovered=true;is&=t;if(!one||pc[is]<2)break;}
 if(!uncovered||one&&pc[is]>=2){let allowed=[];if(!uncovered&&zero)allowed.push(0);if(one){for(const pair of valid){if(uncovered&&(pair&is)!==pair)continue;const i=31-Math.clz32(pair&-pair),j=31-Math.clz32(pair^(pair&-pair));if((O&pair)===pair||((I>>i&1)&&(R[i]>>j&1))||((I>>j&1)&&(R[j]>>i&1)))continue;allowed.push(pair);}}
  if(allowed.length)stats.empty++;for(const hole of allowed){if(hole)stats.oneholes++;else stats.unforced++;const oldOrd=T.slice(),r=[...rowsI,O];for(const pair of valid){if(pair===hole||(O&pair)===pair)continue;const b=pair&-pair,i=31-Math.clz32(b),j=31-Math.clz32(pair^b);if(((I>>i&1)&&(R[i]>>j&1))||((I>>j&1)&&(R[j]>>i&1)))continue;oldOrd.push((1<<n)|pair);}if(oldOrd.length!==legal.get(k+(hole?32:0)))throw Error('link reconstruction');emit(r,oldOrd,h0+!!hole,{I,O,hole});}
 }}if(!O)break;}
 }return stats;}
function twinGroups(R,T){const n=R.length,edges=new Set(T),groups=[];function same(i,j){const x=(1<<i)|(1<<j),sw=m=>{const p=m&x;return !p||p===x?m:m^x;};for(let v=0;v<n;v++)if(R[v===i?j:v===j?i:v]!==sw(R[v]))return false;return T.every(m=>edges.has(sw(m)));}for(let i=0;i<n;i++){const g=groups.find(c=>same(i,c[0]));if(g)g.push(i);else groups.push([i]);}return groups;}
function fastLast(R,T){const n=16,M=65535,ds=R.map(v=>{let k=0;for(;v;v&=v-1)k++;return k;}),pin=Array(n).fill(0),ind=Array(n).fill(0),ff=Array(n).fill(0);for(const t of T)for(let i=0;i<n;i++)if(t>>i&1)pin[i]++;for(let j=0;j<n;j++)for(let m=R[j];m;m&=m-1){const i=31-Math.clz32(m&-m);ind[i]++;ff[i]+=ds[j]-1;}
 const C=d=>d*(d-1)/2,H=ds.map((d,i)=>105-pin[i]-C(d)-ff[i]),a=ds.reduce((x,y)=>x+y,0),p=404-T.length;
 const out={incoming:0,degrees:0,pairs:0,legal:0,witness:null};if(ds.some(d=>d<4||d>6))return out;
 let must=0,may=0;for(let i=0;i<n;i++){if(ds[i]===4)must|=1<<i;if(ds[i]===5)may|=1<<i;}
 function pop(m){let t=0;for(;m;m&=m-1)t++;return t;}
 for(const d of [5,6]){const want=100-a-d;if(p<70||p+d>80)continue;
 for(let z=may;;z=(z-1)&may){const I=z|must;
 if(pop(I)===want){let forks=C(d);for(let m=I;m;m&=m-1)forks+=ds[31-Math.clz32(m&-m)];if(120-forks===p){out.incoming++;const after=pin.map((x,i)=>x+15-((I>>i&1)?ds[i]:0));for(let m=I;m;m&=m-1)for(let e=R[31-Math.clz32(m&-m)];e;e&=e-1)after[31-Math.clz32(e&-e)]--;
 let require=0,permit=M^I,bad=false;for(let i=0;i<n;i++){const di=ds[i]+(I>>i&1);let yes=0;for(let o=0;o<=1;o++){if(o&&(I>>i&1))continue;const pp=after[i]-o*(d-1),blank=16-di-ind[i]-o;if(pp<70||pp+di>80)continue;yes|=1<<o;}if(!yes){bad=true;break;}if(yes===2)require|=1<<i;if(yes===1)permit&=~(1<<i);}
 if(!bad&&pop(require)<=d&&pop(permit)>=d){out.degrees++;const t0=T.filter(t=>{for(let e=t&I;e;e&=e-1)if(R[31-Math.clz32(e&-e)]&t)return false;return true;}),opt=permit^require;for(let u=opt;;u=(u-1)&opt){const O=u|require;if(pop(O)===d){out.pairs++;if(t0.every(t=>{const q=t&O;return q&(q-1);})){out.legal++;out.witness={R,I,O,T};}}if(!u)break;}}}}
 if(!z)break;}}return out;
}

function independentLast(rows,ordinary) {
  const bitcounts=sizes(16),oldOut=rows.map(m=>bitcounts[m]),oldDegree=Array(16).fill(0);
  for(const t of ordinary)for(let bits=t;bits;bits&=bits-1)oldDegree[31-Math.clz32(bits&-bits)]++;
  const before=oldOut.reduce((a,b)=>a+b,0),all=65535;
  const z={incoming:0,degrees:0,pairs:0,legal:0,explicitOuts:0,witness:null};
  for(const k of [5,6]){
    const indegree=100-before-k,newPointDegree=404-ordinary.length;
    if(indegree<0||newPointDegree<70||newPointDegree+k>80)continue;
    const expected=120-newPointDegree-k*(k-1)/2;
    function choose(i,I,n,cost) {
      if(n>indegree||n+16-i<indegree||cost>expected)return;
      if(i<16){if(oldOut[i]===5||oldOut[i]===6)choose(i+1,I,n,cost);
        if(oldOut[i]===4||oldOut[i]===5)choose(i+1,I|(1<<i),n+1,cost+oldOut[i]);return;}
      if(n!==indegree||cost!==expected)return;z.incoming++;
      const d=oldOut.map((a,j)=>a+(I>>j&1)),base=oldDegree.slice();
      for(let i=0;i<16;i++)for(let j=0;j<i;j++){
         if(((I>>i&1)&&(rows[i]>>j&1))||((I>>j&1)&&(rows[j]>>i&1)))continue;
         base[i]++;base[j]++;
      }
      const complement=all^I;
      let any=false;
      for(let O=complement;;O=(O-1)&complement){
        if(bitcounts[O]===k){z.explicitOuts++;
          const valid=base.every((p,i)=>{let actual=p-((O>>i&1)?k-1:0);return actual>=70&&actual+d[i]<=80;});
          if(valid){any=true;z.pairs++;if(ordinary.every(t=>{const m=t&O;if(m&(m-1))return true;for(let b=t&I;b;b&=b-1)if(rows[31-Math.clz32(b&-b)]&t)return true;return false;})){z.legal++;z.witness={I,O};}}
        }if(!O)break;
      }if(any)z.degrees++;
    }choose(0,0,0,0);
  }return z;
}
function run275(R,T,last){const groups=twinGroups(R,T),keys=new Set,out={first:null,groupSizes:groups.map(g=>g.length),marked:0,canonical:0,incoming:0,degrees:0,pairs:0,legal:0,explicitOuts:0,witness:null};out.first=extendMarked(15,R,T,30,{holes:[0,1],allow:(e,a,d)=>e>=328&&e<=334&&d>=3&&d<=7},(S,U,h,{I,O,hole})=>{
 out.marked++;const key=groups.map(g=>g.map(i=>(I>>i&1)+2*(O>>i&1)+4*(hole>>i&1)).sort().join('')).join('/');if(keys.has(key))return;keys.add(key);out.canonical++;if(h===30)throw Error('zero-hole first branch requires H30 solver');const z=last(S,U);for(const k of ['incoming','degrees','pairs','legal'])out[k]+=z[k];out.explicitOuts+=(z.explicitOuts||0);if(z.witness)out.witness=z.witness;});return out;}
function parseOrdinary(n,word){const t=[];let at=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[at++]==='1')t.push((1<<i)|(1<<j)|(1<<k));if(at!==word.length)throw Error('word length');return t;}
const assert=require('node:assert/strict');const records=require('./parents.json'),expected=require('./receipt.json');
const mode=process.argv[2]||'direct';if(!['direct','interval'].includes(mode))throw Error('expected direct or interval');
const small=extendMarked(2,[0,0],[],0,{holes:[0,1],allow:()=>true},()=>{});
assert.equal(small.unforced,9);assert.equal(small.oneholes,8);
let total=0;for(const [i,v] of records.entries()){const T=parseOrdinary(15,v.word);assert.equal(T.length,275);assert.ok(v.rows.every(r=>sizes(15)[r]===5));const result=run275(v.rows,T,mode==='direct'?independentLast:fastLast);assert.deepEqual(result,expected[mode][i]);total+=result.legal;}
console.log(JSON.stringify({mode,parents:records.length,legal:total,positiveControl:small}));