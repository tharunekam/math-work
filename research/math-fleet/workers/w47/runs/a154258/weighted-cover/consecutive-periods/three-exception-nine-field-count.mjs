// Run from this W47 consecutive-periods directory with Node 20 or later.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function tinyCost(p,T,norm,census){
 const O=T/gcd(T,12),M=262144,mask=M-1,mod=BigInt(M-1),P=BigInt(p),f=[0n,1n];function gcd(a,b){return b?gcd(b,a%b):a}
 for(let i=2;i<12*O;i++)f.push((f[i-1]+f[i-2])%P);const X=[],Y=[];for(let h=0;h<6;h++){X.push(Array.from({length:O},(_,i)=>Number(f[2*h+12*i]&mod)));Y.push(Array.from({length:O},(_,j)=>Number(f[2*h+12*j]**2n%P&mod)))}
 const peaks=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){
 const ct=new Uint32Array(M);for(const x of X[h])for(const y of Y[g])ct[(x+y)&mask]++;
 let mx=0;const r=Number(P&mod);for(let i=0;i<M;i++)mx=Math.max(mx,ct[i]+ct[(i+r)&mask]);peaks.push(mx)}
 const S=1n<<60n;let mu=S;for(let j=0;j<3;j++)if(j===0?norm%4===0:norm%[2,3,5][j]===0)mu=mu*BigInt(census.survival[j])/S;
 const upper=(BigInt(Math.max(...peaks))*S*S+BigInt(O*O)*mu-1n)/(BigInt(O*O)*mu);
 return {p,T,O,peaks,upper:String(upper)}
}
function secondOrders(census,weighted,stock,known,localized,primitive,late,first,extra){
 const Z=1n<<60n;const b=weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);if(!p)return price(e).upper;const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work',gen=new Function(b)()(census,{});
 function fb(n){let x=0n,y=1n;for(const t of n.toString(2)){const a=x*(2n*y-x),c=x*x+y*y;if(t==='0'){x=a;y=c}else{x=c;y=a+c}}return [x,y]}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}const GS=new Map;function G(n){if(!GS.has(n)){const [x,y]=fb(n);GS.set(n,gcd(x,y-1n))}return GS.get(n)}
 const all=[...stock.checked,...known.extra,...known.raw,...primitive.checks,...late.large_factor_costs,...localized.prime_costs,...extra],by=new Map;
 for(const a of all){const p=BigInt(a.p),defaultPrice=gen(a.d,Number(p>1000000000000n?1000000000000n:p)),prior=by.get(a.p);
 const cost=a.bound.map((z,k)=>[BigInt(z.upper),defaultPrice,...(prior?[prior.price[k]]:[])].reduce((x,y)=>x<y?x:y));by.set(a.p,{p:a.p,d:a.d,price:cost})}
 const rows=[];for(let a=0;a<=8;a++)for(let j=0;j<=4;j++)for(let k=0;k<=3;k++){
 if(!((a>=2&&(j||k))||(j&&k)))continue;const n=2**a*3**j*5**k,top=gen(n,0);if(16n*top<Z)continue;let R=G(6*n);
 for(const q of [2,3,5])if(!(n%q))for(let h;(h=gcd(R,G(6*n/q)))>1n;)R/=h;while(R%2n===0n)R/=2n;
 const cs=[];for(const x of by.values())if(x.d===n){const p=BigInt(x.p);if(R%p)throw Error('bad field '+n+' '+p);while(!(R%p))R/=p;cs.push({p:x.p,price:x.price.map(String)})}
 if(R!==1n)cs.push({p:null,price:[String(top),String(top)]});rows.push({d:n,unknown_primitive:String(R),unknown_digits:R===1n?0:String(R).length,fields:cs})}
 rows.sort((a,b)=>a.d-b.d);
 const possible=first.heavy.map(x=>{const p=x.p,y=x.price.map(BigInt);if(y.some(v=>8n*v>=7n*Z))throw Error('first cap');
 const a=rows.map(r=>({d:r.d,fields:r.fields.filter(t=>t.p!==p&&y.some((v,k)=>v+2n*BigInt(t.price[k])>=Z)).map(t=>t.p)})).filter(r=>r.fields.length);
 return {first:p,possible_second:a,count_orders:a.length,largest_order:a.at(-1)?.d,count_named:a.flatMap(r=>r.fields).filter(x=>x!==null).length,count_unknown:a.filter(r=>r.fields.includes(null)).length}})
 return {raw_orders:rows,second:possible};
}
function exactT(d,s){const p=BigInt(s);
 function returns(n){let a=0n,b=1n;for(const bit of n.toString(2)){const c=(a*((2n*b-a+p)%p))%p,e=(a*a+b*b)%p;if(bit==='0'){a=c;b=e}else{a=e;b=(c+e)%p}}return a===0n&&b===1n}
 let n=6*d;if(!returns(n))throw Error('nonperiod');for(const q of [2,3,5])while(!(n%q)&&returns(n/q))n/=q;
 function gcd(a,b){return b?gcd(b,a%b):a}if(n/gcd(n,6)!==d)throw Error('period normalization');return n;
}
function allSecond(x){
 const [weighted,census,stock,known,localized,primitive,late,one,ternary,odd,exact,stage,cert]=x;
 const Z=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,lower=census.survival.map(BigInt);
 for(const [j,nextH] of [[0,256],[1,243],[2,625]])if(32n*Z>=BigInt(nextH)*lower[j])throw Error('cutoff');
 const enlarged=[];for(const e of cert.entries){let d=e.normalized_period,t=d;for(const q of [2,3,5])while(!(t%q))t/=q;if(t!==1)continue;
 if(e.status!=='certified')throw Error('missing prime certificate');const p=e.candidate,T=exactT(d,p),h=tinyCost(p,T,d,census);enlarged.push({p,T,d,bound:[{upper:h.upper},{upper:h.upper}]})}
 const base=secondOrders(census,weighted,stock,known,localized,primitive,late,stage.first,enlarged);
 const nine=[41,107,181,541,2161,2521,103681,241,109441].map(String),generic=new Function(weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work')()(census,{});
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 const genericRows=base.raw_orders.map(row=>{const d=row.d,pr=late.primitive_scan.rows.find(r=>r.d===d);let unknown=BigInt(row.unknown_primitive),large=false;
 if(unknown>1n&&pr){const scanned=BigInt(pr.residual);let u=unknown;for(let g;(g=gcd(u,scanned))>1n;)u/=g;
 const seen=pr.sequences.flatMap(s=>s.witnesses);large=u===1n&&seen.every(v=>unknown%BigInt(v)!==0n)}
 const fields=row.fields.map(f=>({p:f.p,price:f.price.map(y=>[BigInt(y),...(d%25===0?[ceil(Z*Z,25n*lower[2])]:[]),...(d%27===0?[ceil(Z*Z,27n*lower[1])]:[]),...(large&&f.p===null?[generic(d,late.primitive_scan.max+1)]:[])].reduce(min)).map(String)}));
 return {d,unknown_digits:row.unknown_digits,unknown_has_large_cutoff:large,fields}
 });
 const marginal=genericRows.flatMap(r=>r.fields.filter(f=>!nine.includes(f.p)).map(f=>({d:r.d,...f})));
 let G=Z/16n;for(const z of marginal)for(const p of z.price)if(BigInt(p)>G)G=BigInt(p);
 return {nine,G:String(G),genericRows,largest_unnamed:marginal.filter(r=>r.price.includes(String(G)))};
}
function allNine(x,nine){
 const [,census,stock,known,local,,,one,ternary,odd,exact,stage]=x;
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
 function knapsack(values,cap){if(cap<=0n)throw Error('nonpositive mass'); // Sparse arrays omit only zero entries.
  values.sort((a,b)=>a>b?-1:a<b?1:0);let rem=cap,num=0n;for(const v of values){if(rem<=0n)break;const w=min(rem,S);num+=v*w;rem-=w}return ceil(num,cap)
 }
 const surv=census.survival.map(BigInt),ph=[undefined, {...ternary.joint,den:6561},odd.joint.find(x=>x.q===5),odd.joint.find(x=>x.q===7)];
 const abc=Array.from({length:36},(_,i)=>[0n,...[1,2,3].map(j=>surv[j]+BigInt(ph[j].cells[i][0]-ph[j].lower)*S/BigInt(ph[j].den))]);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function estimate(p,T){
  const P=BigInt(p),O=T/gcd(T,12),B=O&-O,axes=[];let rest=O/B;for(const [i,q] of [[1,3],[2,5],[3,7]]){let z=1;while(rest%q===0){z*=q;rest/=q}if(z>1)axes.push([i,z])}if(rest!==1||axes.length>2)throw Error('unsupported dimensions');
  const [i1,u]=axes[0]??[0,1],[i2,v]=axes[1]??[0,1],U=u*u,V=v*v;
  const fib=[0n,1n];for(let i=2;i<12*O;i++)fib.push((fib[i-1]+fib[i-2])%P);
  const byParity=[new Map,new Map],low=[3,7,23],L=Math.max(4,B),fL=low.map(p=>{let a=[0,1];for(let j=2;j<12*L;j++)a.push((a[j-1]+a[j-2])%p);return a}),ws=[];
  for(let h=0;h<6;h++)for(let g=0;g<6;g++){
   if(h%3===0&&g%3===0)continue;const par=Number((h%3)*(g%3)!==0),ac=abc[6*h+g];
   const massU=BigInt(U)*(i1?ac[i1]:S),massV=BigInt(V)*(i2?ac[i2]:S);
   for(let b=0;b<B*B;b++){const vals=[];for(let i=Math.floor(b/B);i<L;i+=B)for(let t=b%B;t<L;t+=B)vals.push(low.map((p,j)=>(fL[j][2*h+12*i]+fL[j][2*g+12*t]**2)%p));
    ws[(6*h+g)*B*B+b]=Array.from({length:483},(_,sig)=>{const r=[sig%3,Math.floor(sig/3)%7,Math.floor(sig/21)];return vals.filter(v=>v.every((x,j)=>x!==r[j])).length})}
   const ys=Array.from({length:O},(_,k)=>fib[2*g+12*k]**2n%P),local=new Map;
   for(let i=0;i<O;i++){const x=fib[2*h+12*i];for(let k=0;k<O;k++){const r=(x+ys[k])%P,b=(i%B)*B+k%B,a=(i%u)*u+k%u,c=(i%v)*v+k%v;
     let rr=local.get(r);if(!rr){rr=new Map;local.set(r,rr)}let cc=rr.get(b);if(!cc){cc=[];rr.set(b,cc)}cc.push([a,c]);
   }}
   for(const [r,map] of local){
    let agg=byParity[par].get(r);if(!agg){agg=[];byParity[par].set(r,agg)}
    for(const [b,cells] of map){const rows=new Map,cols=new Map;for(const [a,c] of cells){rows.set(a,(rows.get(a)||0)+1);cols.set(c,(cols.get(c)||0)+1)}
     const eval1=(ns,other,self)=>knapsack([...ns.values()].map(n=>min(S,ceil(BigInt(n)*S*S,other))),self);
     agg.push([min(eval1(rows,massV,massU),eval1(cols,massU,massV)),(6*h+g)*B*B+b])
    }
   }
  }
  return byParity.map((map,k)=>{const sigs=Array.from({length:483},()=>[]);for(const [r,vs] of map){vs.sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0);for(let sig=0;sig<483;sig++){
   const cap=(BigInt(one.dyadic_survival[k])+BigInt(local.binary_prefix_lower[k][sig]-1112)*S/4096n)*BigInt(16*L*L);let rem=cap,val=0n;for(const [x,i] of vs){if(rem<=0n)break;const w=min(rem,BigInt(ws[i][sig])*S);rem-=w;val+=w*x}
   const u=ceil(val,cap);if(128n*u>33n*S)sigs[sig].push([Number(r),String(u)])
  }}return sigs.map(x=>x.sort((a,b)=>a[0]-b[0]))})
 }

 const core=exact.slice(exact.indexOf('function conditionalBinary'),exact.indexOf('function smallResidues'));
 const [small,small181]=new Function(core+';return [conditionalBinary,small181]')();
 const extra=[...stock.checked,...known.extra,...known.raw],out=[];
 for(const label of nine){const p=Number(label),row=stage.first.heavy.find(y=>y.p===label)??extra.find(y=>y.p===label);
 if(!row)throw Error('missing field '+label);const T=row.T,price=row.price??row.bound.map(z=>z.upper),raw=estimate(label,T);let specialized=null;
 if([41,107,2521].includes(p)){const q=p===107?3:5,t=q===3?ternary.joint:odd.joint.find(i=>i.q===q);specialized=small(p,T,q,local.localized_odd.find(i=>i.q===q),{...t,survive:census.survival[q===3?1:2],binary:one.dyadic_survival},local.binary_prefix_lower)}
 if([181,541].includes(p))specialized=small181(p,census,one,ternary,odd,local);
 const rows=raw.map((ar,k)=>{const by=new Map((specialized?.[k].all??[]).map(([r,s])=>[Number(r),s]));return ar.map((rr,j)=>rr.map(([r,rawCost])=>{
 const ref=specialized?BigInt(by.get(r)[j]):S;return [r,String(min(min(BigInt(rawCost),BigInt(price[k])),ref))]}).filter(([,a])=>128n*BigInt(a)>33n*S))});
 out.push({p,T,rows})
 }
 return out;
}
function countThree(tables,baseline){
 const S=1n<<60n,G=BigInt(baseline);if(128n*G<=33n*S||3n*G>=S)throw Error('truncation or baseline');
 const product=xs=>xs.reduce((a,b)=>a*b,1n),P=product(tables.map(x=>BigInt(x.p)));const certified=[];
 for(let k=0;k<2;k++){const rows=[];
 for(let s=0;s<483;s++){
  const hs=tables.map(t=>{const seen=new Set,counts=new Map;for(const [r,val] of t.rows[k][s]){if(r<0||r>=t.p||seen.has(r))throw Error('residue range');seen.add(r);
     const z=BigInt(val);if(z>G)counts.set(z,(counts.get(z)??0)+1)}
   const bins=Array.from(counts,([v,m])=>({v,m})).sort((x,y)=>x.v<y.v?-1:1);
   let total=t.p-bins.reduce((a,b)=>a+b.m,0);const low=total;for(const b of bins){total+=b.m;b.prefix=total}return {low,bins}});
  function multiplicity(h,t){let a=0,b=h.bins.length;while(a<b){const m=(a+b)>>1;if(h.bins[m].v<=t)a=m+1;else b=m}return a?h.bins[a-1].prefix:h.low}
  let good=product(hs.map(h=>BigInt(h.low)));
  for(let i=0;i<hs.length;i++)for(const x of hs[i].bins){
   if(x.v+2n*G<S)good+=BigInt(x.m)*product(hs.map((h,j)=>i===j?1n:BigInt(h.low)));
   for(let j=0;j<hs.length;j++)if(i!==j)for(const y of hs[j].bins){
    if(x.v<y.v||(x.v===y.v&&i>j))continue;const maxThird=S-1n-x.v-y.v;if(maxThird<G)continue;
    let w=BigInt(x.m*y.m);
    for(let a=0;a<hs.length;a++)if(a!==i&&a!==j){const cap=y.v-(a<j?1n:0n);w*=BigInt(multiplicity(hs[a],cap<maxThird?cap:maxThird))}
    good+=w;
   }
  }
  if(good<0n||good>P)throw Error('count');rows.push(String(good));
 }
 certified.push(rows);
 }
 const sums=certified.map(rs=>rs.reduce((a,b)=>a+BigInt(b),0n)),den=483n*P;
 return {field_moduli:tables.map(t=>t.p),scale:String(S),unnamed_cap:String(G),measure_denominator_per_parity:String(den),certified_per_parity:sums.map(String),certified_both_parities:String(sums[0]+sums[1]),total_both_parities:String(2n*den),by_binary_signature:certified};
}
function testCount(){
 const S=1n<<60n,G=S*27n/100n;
 const ps=[3,5,7,11],vals=[[27,40,40],[30,36,45,29,51],[30,35,27,44,28,35,42],[35,41,45,27,27,29,41,42,51,49,45]];
 const ts=ps.map((p,i)=>({p,rows:[0,1].map(()=>Array.from({length:483},()=>vals[i].map((v,r)=>[r,String(S*BigInt(v)/100n)])))}));
 let naive=0n;for(const a of vals[0])for(const b of vals[1])for(const c of vals[2])for(const d of vals[3]){
  const v=[...Array(3).fill(G),...[a,b,c,d].map(w=>S*BigInt(w)/100n)].sort((x,y)=>x>y?-1:x<y?1:0);if(v[0]+v[1]+v[2]<S)naive++;
 }
 const counted=countThree(ts,String(G));if(counted.certified_per_parity.some(n=>BigInt(n)!==483n*naive))throw Error('three-field counting self-check');
 return {total:ps.reduce((a,b)=>a*b,1),direct:String(naive),by_criterion:counted.by_binary_signature[0][0]};
}
const inputs=[["two-weighted-exceptions.mjs","38cdd9366b4fcf09af92a8bd4592814af35d31bb"],["two-exception-census.json","2e678870c4fc62fa548f3e294bf4e0251727d453"],["two-exception-characteristic-costs.json","a3aaf0cf8820c7b3a90c37150a1c4e66418865f5"],["two-exception-prime-support-results.json","189d0f3476d9514f545c7b7602677a529465b30f"],["two-exception-localized-fibers.json","04315d4c6fa6137e1b47037e54ed400424375c59"],["two-exception-primitive-characteristics.json","5fe7718bbe6b6f4eb401abd012bc60a6583a072f"],["two-exception-large-residuals.json","ef4d510fadcae06758be5509347a2f077129f326"],["at-least-two-exceptional.json","22431078ae12bdd7c370562f1140cba3807bf590"],["coupled-ternary-towers.json","6382d103323061477b479ba2b8be90c314602245"],["doubled-prime-power-towers.json","9ee1be3627e68a60365c7a1517138b02acf87040"],["two-exception-final.mjs","a27034d7042f2a6ab90b015d8ead57143b723f7e"],["three-exception-heavy-rows.json","b8fdf6f03360701f692af0d735cf9af66fdd9d2d"],["primecert/received/receipt.json","a5948445c6fb193ed1dbf3024167a2ba26d2a351"]];
const values=inputs.map(([name,expected])=>{
 const b=readFileSync(name);if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==expected)throw Error('wrong input '+name);
 return name.endsWith('.mjs')?b.toString():JSON.parse(b.toString())
});
const direct_check=testCount(),reduction=allSecond(values),tables=allNine(values,reduction.nine),count=countThree(tables,reduction.G);
if(process.argv.includes('--residue-tables'))console.log(JSON.stringify(tables));else console.log(JSON.stringify({direct_check,reduction,count}));