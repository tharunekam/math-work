// Run: node three-exception-heavy-rows.mjs from the W47 consecutive-periods directory.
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
function heavyCensus(weighted,census,stock,known,localized,primitive,late,primes,field25,field27){
 const W=1n<<60n;if(field25.q!==25||field25.any_coset_maximum>25||field27.q!==27||field27.any_coset_maximum>27)throw Error('prime-power grid cap');
 if(3n*W>=25n*BigInt(census.survival[2])||3n*W>=27n*BigInt(census.survival[1])||6n*W>=64n*BigInt(census.survival[0]))throw Error('coordinate cap');
 const bc=weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);if(!p)return price(e).upper;const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work';
 const generic=new Function(bc)()(census,{}),possible=[];for(let a=0;a<=6;a++)for(let j=0;j<=2;j++)for(let k=0;k<=1;k++){
 if(!((a>=2&&(j||k))||(j&&k)))continue;const d=2**a*3**j*5**k;if(3n*generic(d,null)>=W)possible.push(d)}possible.sort((a,b)=>a-b);
 const gp=primes.entries.find(x=>x.normalized_period===1440&&x.status==='certified');if(!gp)throw Error('missing PARI receipt');
 const other=tinyCost(gp.candidate,8640,1440,census),costs=[...stock.checked,...known.extra,...known.raw,...primitive.checks,...late.large_factor_costs,...localized.prime_costs,{p:other.p,d:1440,T:8640,bound:[{upper:other.upper},{upper:other.upper}]}];
 const A=new Map;for(const row of costs){if(!possible.includes(row.d))continue;const prev=A.get(row.p),price=row.bound.map(y=>BigInt(y.upper)),p=BigInt(row.p),g=generic(row.d,Number(p>1000000000000n?1000000000000n:p));
 A.set(row.p,{p:row.p,d:row.d,T:row.T,price:price.map((a,i)=>[a,g,...(prev?[prev.price[i]]:[])].reduce((a,b)=>a<b?a:b))})}
 const F=[0n,1n];for(let i=2;i<=6*Math.max(...possible)+1;i++)F.push(F[i-1]+F[i-2]);function gcd(a,b){while(b)[a,b]=[b,a%b];return a}const G=n=>gcd(F[n],F[n+1]-1n);
 const rows=[];for(const d of possible){let R=G(6*d);for(const q of [2,3,5])if(!(d%q))for(let h;(h=gcd(R,G(6*d/q)))>1n;)R/=h;while(R%2n===0n)R/=2n;const fields=[];
 for(const a of A.values())if(a.d===d){const p=BigInt(a.p);if(R%p)throw Error('inaccurate normalized support '+d+','+p);while(!(R%p))R/=p;fields.push({...a,price:a.price.map(String)})}if(R!==1n)throw Error('unresolved normalized support '+d+' '+R);rows.push({d,fields})}
 const yes=rows.flatMap(r=>r.fields).filter(v=>v.price.some(a=>3n*BigInt(a)>=W)).sort((a,b)=>Number(a.p)-Number(b.p));return {possible_orders:possible,proved_supports:rows,large_characteristic_1440:other,heavy:yes};
}
function heavyResidues(census,one,ternary,odd,local,known,allProgram){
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
   if(3n*ceil(val,cap)>=S)sigs[sig].push(Number(r))
  }}return sigs.map(x=>x.sort((a,b)=>a-b))})
 }

 const core=allProgram.slice(allProgram.indexOf('function conditionalBinary'),allProgram.indexOf('function smallResidues'));
 const [small,small181]=new Function(core+';return [conditionalBinary,small181]')();const out=[];
 for(const row of known.heavy){const n=Number(row.p),raw=estimate(row.p,row.T);let ref=null;
 if([41,107].includes(n)){const q=n===41?5:3,t=q===3?ternary.joint:odd.joint.find(x=>x.q===5);ref=small(n,row.T,q,local.localized_odd.find(x=>x.q===q),{...t,survive:census.survival[q===3?1:2],binary:one.dyadic_survival},local.binary_prefix_lower)}
 if(n===181)ref=small181(181,census,one,ternary,odd,local);
 const vals=raw.map((ar,k)=>{const prices=new Map((ref?.[k].all??[]).map(([r,s])=>[Number(r),s]));return ar.map((rr,j)=>rr.filter(r=>3n*BigInt(row.price[k])>=S&&(!ref||3n*BigInt(prices.get(r)[j])>=S)))});
 out.push({p:row.p,T:row.T,possible_heavy_residues:vals})
 }
 const modulus=483n*out.reduce((a,z)=>a*BigInt(z.p),1n),counts=[];for(let k=0;k<2;k++){let n=0n;for(let j=0;j<483;j++)n+=out.reduce((a,z)=>a*(BigInt(z.p)-BigInt(z.possible_heavy_residues[k][j].length)),1n);counts.push(String(n))}
 const total=BigInt(counts[0])+BigInt(counts[1]);return {rows:out,signature:'(n mod 3)+3(n mod 7)+21(n mod 23)',odd_modulus:String(modulus),counts_by_parity:counts,all_numerator:String(total),all_denominator:String(2n*modulus)}
}
const names=["two-weighted-exceptions.mjs","two-exception-census.json","two-exception-characteristic-costs.json","two-exception-prime-support-results.json","two-exception-localized-fibers.json","two-exception-primitive-characteristics.json","two-exception-large-residuals.json","primecert/received/receipt.json","three-exception-prime-power-traces-25.json","three-exception-prime-power-traces-27.json","at-least-two-exceptional.json","coupled-ternary-towers.json","doubled-prime-power-towers.json","two-exception-final.mjs"];
const entries=names.map(x=>readFileSync(x,'utf8'));
function check(i,expected){const b=Buffer.from(entries[i]);if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==expected)throw Error('unexpected source '+names[i])}
check(0,'38cdd9366b4fcf09af92a8bd4592814af35d31bb');check(13,'a27034d7042f2a6ab90b015d8ead57143b723f7e');check(7,'a5948445c6fb193ed1dbf3024167a2ba26d2a351');check(8,'9a5db6e5c6670891e0152b2d6aeff43927deff16');check(9,'ddf37d3387ba0393feca08809385baf88e5ddc3a');
const x=entries.map((s,i)=>i===0||i===13?s:JSON.parse(s));const first=heavyCensus(...x.slice(0,10));const residues=heavyResidues(x[1],x[10],x[11],x[12],x[4],first,x[13]);console.log(JSON.stringify({first,residues}));
