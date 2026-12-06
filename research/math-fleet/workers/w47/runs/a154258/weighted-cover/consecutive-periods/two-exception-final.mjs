// Exact integer replay. Run from the W47 consecutive-periods directory with Node >= 20.
// Usage: node two-exception-final.mjs [absolute input directory]
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {createHash} from 'node:crypto';

function conditionalBinary(p,T,q,loc,base,binary){
 const Z=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const Q=q===3?81:125,N=Q*Q,B=2,O=B*q,P=BigInt(p),ps=[3,7,23],L=4;const opts=binary[0].map((_,z)=>[z%3,Math.floor(z/3)%7,Math.floor(z/21)]);
 const fib=n=>{const f=[0n,1n];for(let i=2;i<12*Math.max(O,L);i++)f.push((f[i-1]+f[i-2])%n);return f};
 const counts=m=>{let k=0;while(m){m&=m-1;k++}return k},smallFib=ps.map(p=>fib(BigInt(p))),F=fib(P),u=[new Map,new Map],W=[],nrm=BigInt(base.survive),tail=ceil(BigInt(base.lower)*Z,BigInt(N))-nrm;
 const phaseData=new Map(loc.phase_rows.map(([ph,z])=>[ph,new Map(z.map(([m,b])=>[m,b]))]));
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(h%3===0&&g%3===0)continue;const ci=6*h+g,k=Number((h%3)*(g%3)!==0),t=phaseData.get(ci),rho=nrm+BigInt(base.cells[ci][0]-base.lower)*Z/BigInt(N),masks=new Map;
  for(let i=0;i<O;i++)for(let j=0;j<O;j++){const r=String((F[2*h+12*i]+F[2*g+12*j]**2n)%P),b=(i%B)*B+j%B,row=masks.get(r)??new Uint32Array(B*B);row[b]|=1<<((i%q)*q+j%q);masks.set(r,row)}
  for(let b=0;b<B*B;b++){const rows=[];
   for(let i=Math.floor(b/B);i<L;i+=B)for(let j=b%B;j<L;j+=B)rows.push(ps.map((p,l)=>Number((smallFib[l][2*h+12*i]+smallFib[l][2*g+12*j]**2n)%BigInt(p))));
   W[ci*B*B+b]=opts.map(rs=>rows.filter(x=>x.every((v,j)=>v!==rs[j])).length);
  }
  for(const [r,bs] of masks){const cells=u[k].get(r)??[];for(let b=0;b<bs.length;b++){
   const m=bs[b];if(!m)continue;const mc=BigInt(counts(m)),raw=min(Z,ceil(mc*Z*Z,BigInt(q*q)*rho));let value=raw;
   if(t.has(m)){const inside=mc*Z/BigInt(q*q)+1n,outside=max(0n,BigInt(t.get(m))*Z/BigInt(N)-tail);value=min(value,ceil(inside*Z,inside+outside))}
   cells.push([value,ci*B*B+b])}u[k].set(r,cells)}
 }
 return u.map((map,k)=>{const caps=opts.map((o,j)=>16n*BigInt(L*L)*(BigInt(base.binary[k])+(BigInt(binary[k][j]-1112)*Z/4096n)));const output=opts.map(()=>0n),all=[];
 for(const [r,rows] of map){const vals=[];rows.sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0);
  for(let j=0;j<opts.length;j++){let rem=caps[j],num=0n;for(const [v,b] of rows){if(rem<=0n)break;const x=min(rem,BigInt(W[b][j])*Z);rem-=x;num+=v*x}const cost=ceil(num,caps[j]);if(cost>output[j])output[j]=cost;vals.push(String(cost))}all.push([r,vals])}
 return {upper:String(output.reduce(max)),conditional:output.map(String),all}
 })
}

function small181(p,census,one,tern,odd,loc){
 const S=1n<<60n,min=(a,b)=>a<b?a:b,ceil=(a,b)=>(a+b-1n)/b,U=9,V=25;
 const F=[0,1];for(let n=2;n<180;n++)F.push((F[n-1]+F[n-2])%p);
 const t3=tern.joint,t5=odd.joint[0],results=[new Map,new Map],stat=[0,0],lowps=[3,7,23],fs=lowps.map(q=>{const f=[0,1];for(let n=2;n<48;n++)f.push((f[n-1]+f[n-2])%q);return f});
 const opt=Array.from({length:483},(_,j)=>[j%3,Math.floor(j/3)%7,Math.floor(j/21)]),ws=[];
 function exactPrice(mask,ua,va){const row=[];for(let j=0;j<U;j++)if(mask[j]?.length)row.push(j);
  const dec=Number(ua/S),rest=ua%S,full=[],base=Array(V).fill(0n);let best=0n;
  function score(last){const tmp=base.slice();if(last!==-1)for(const v of mask[last]??[])tmp[v]+=rest;
   tmp.sort((a,b)=>a>b?-1:a<b?1:0);let rem=va,num=0n;for(const a of tmp){if(rem<=0n||a===0n)break;const z=min(rem,S);num+=a*z;rem-=z}if(num>best)best=num}
  function search(start,k){if(!k){if(!rest)score(-1);else for(let j=0;j<U;j++)if(!full.includes(j))score(j);return}
   for(let j=start;j+k<=U;j++){full.push(j);for(const x of mask[j]??[])base[x]+=S;search(j+1,k-1);for(const x of mask[j]??[])base[x]-=S;full.pop()}}
  search(0,dec);return ceil(best*S,ua*va)
 }
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const k=Number((h%3)*(g%3)!==0),ci=6*h+g;
 const m3=9n*(BigInt(census.survival[1])+BigInt(t3.cells[ci][0]-t3.lower)*S/6561n),m5=25n*(BigInt(census.survival[2])+BigInt(t5.cells[ci][0]-t5.lower)*S/15625n),cat=new Map;
 for(let i=0;i<15;i++)for(let j=0;j<15;j++){const r=(F[2*h+12*i]+F[2*g+12*j]**2)%p,row=(i%3)*3+j%3,col=(i%5)*5+j%5,mat=cat.get(r)??[];(mat[row]??=[]).push(col);cat.set(r,mat)}
 for(const [r,mat] of cat){const a=results[k].get(r)??[];a.push([exactPrice(mat,m3,m5),ci]);results[k].set(r,a);stat[k]++}
 const bs=[];for(let i=0;i<4;i++)for(let j=0;j<4;j++)bs.push(lowps.map((q,l)=>(fs[l][2*h+12*i]+fs[l][2*g+12*j]**2)%q));ws[ci]=opt.map(v=>bs.filter(x=>x.every((y,z)=>y!==v[z])).length)
 }
 return results.map((map,k)=>{const all=[],max=opt.map(()=>0n);for(const [r,ar]of map){ar.sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0);const vals=opt.map((_,j)=>{const cap=256n*(BigInt(one.dyadic_survival[k])+BigInt(loc.binary_prefix_lower[k][j]-1112)*S/4096n);let rem=cap,num=0n;
 for(const [v,ci] of ar){if(rem<=0n)break;const z=min(rem,BigInt(ws[ci][j])*S);num+=v*z;rem-=z}const v=ceil(num,cap);if(v>max[j])max[j]=v;return String(v)});all.push([String(r),vals])}
 return {all,conditional:max.map(String),upper:String(max.reduce((a,b)=>a>b?a:b))}
 })
}

function smallResidues(weighted,census,one,local,tables,pairs,lowerPrime){
 const S=1n<<60n,min=(a,b)=>a<b?a:b;const code=weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work',builder=new Function(code)(),cache=new Map;
 function otherBound(d,k,j){const beta=BigInt(one.dyadic_survival[k])+BigInt(local.binary_prefix_lower[k][j]-1112)*S/4096n,tag=String(beta);if(!cache.has(tag))cache.set(tag,{f:builder({...census,survival:[tag,...census.survival.slice(1)]},{}),n:new Map});const row=cache.get(tag);if(!row.n.has(d))row.n.set(d,row.f(d,lowerPrime));return row.n.get(d)}
 const out=[];for(const [a,d] of pairs){const tab=tables.find(x=>x.d===a),res=[];for(let k=0;k<2;k++){const b=Array.from({length:483},(_,j)=>otherBound(d,k,j)),allowed=[];
 for(const [r,cs] of tab.bound[k].all){const sig=[];for(let j=0;j<cs.length;j++)if(BigInt(cs[j])+b[j]>=S)sig.push(j);if(sig.length)allowed.push([Number(r),sig])}res.push(allowed.sort((a,b)=>a[0]-b[0]))}
 if(res.some(row=>row.length))out.push({small_p:tab.p,d1:a,d2:d,residues:res})}
 return {small_modulus:41*107*181,rows:out};
}

function excludeOnBinary(tables,pairs,weighted,census,one,tern,odd,loc){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,qs=[2,3,5,7],bits=x=>x.toString(2),core=[3,7,23,47,769,1103,2207,3167],fib=(p,n)=>{const f=[0,1];for(let j=2;j<12*n;j++)f.push((f[j-1]+f[j-2])%p);return f};
 const base=core.map(p=>fib(p,16)),lowrows=[[],[]];for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const k=Number((h%3)*(g%3)!==0),ci=6*h+g;
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)lowrows[k].push([ci,i%2*2+j%2,...core.map((p,t)=>(base[t][2*h+12*i]+base[t][2*g+12*j]**2)%p)])}
 function occ(p,O){const f=fib(p,O),out=new Map,B=O&-O;
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const ci=6*h+g;for(let i=0;i<O;i++)for(let j=0;j<O;j++){
  const r=(f[2*h+12*i]+f[2*g+12*j]**2)%p,bin=(i%B)*B+j%B;let cells=out.get(r);if(!cells){cells=new Uint8Array(36*4);out.set(r,cells)}
  if(B===1){for(let b=0;b<4;b++)cells[4*ci+b]=1}else cells[4*ci+bin]=1
 }}return out}
 const mapping=new Map(tables.map(t=>[t.p,occ(Number(t.p),t.p==='181'?15:t.p==='41'?10:6)])),cache=new Map;
 function maxe(d,q){let h=1;while(d%q===0){d/=q;h*=q}return h}
 function threshold(d){const B=Math.max(1,maxe(d,2)/2),area=B===1?1:B*B/2,counts=qs.slice(1).map((q,j)=>Number(ceil(BigInt(census.survival[j+1])*BigInt(maxe(d,q)**2),S)));
  for(let x=1;x<=5;x++){const n=[x,...counts];for(let U=1;U<15;U++){let u=1,v=1;for(let i=0;i<4;i++)if((U>>i)&1)u*=n[i];else v*=n[i];if(u>((U&1)&&x>1?2:1)&&v>4)return {beta:BigInt(x-1)*S/BigInt(area)+1n,x,B,counts}}}return {beta:S+1n,x:null,B,counts}}
 const head=weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work',builder=new Function(head)(),facs=new Map;
 function upper(d,k,sig){const beta=BigInt(one.dyadic_survival[k])+BigInt(loc.binary_prefix_lower[k][sig]-1112)*S/4096n,key=String(beta);if(!facs.has(key))facs.set(key,{f:builder({...census,survival:[String(beta),...census.survival.slice(1)]},{}),hits:new Map});const row=facs.get(key);if(!row.hits.has(d))row.hits.set(d,row.f(d,68719476737));return row.hits.get(d)}
 function restricted(p,r,k,j){const key=[p,r,k,j].join('|');if(cache.has(key))return cache.get(key);const rows=lowrows[k],act=mapping.get(p).get(r),sig=[j%3,Math.floor(j/3)%7,Math.floor(j/21)],freq=core.slice(3).map(p=>new Uint16Array(p)),peaks=[0,0,0,0,0];let alive=0;
 for(const v of rows){if(act[4*v[0]+v[1]]||v[2]===sig[0]||v[3]===sig[1]||v[4]===sig[2])continue;alive++;for(let t=0;t<5;t++){const n=++freq[t][v[t+5]];if(n>peaks[t])peaks[t]=n}}
 const low=alive-peaks.reduce((a,b)=>a+b,0),beta=BigInt(low-1112)*S/4096n+BigInt(one.dyadic_survival[k]);cache.set(key,beta);return beta}
 const out=[];for(const target of pairs){const {small_p:p,d1,d2}=target,tab=tables.find(t=>t.p===p),need=threshold(d2),per=[];for(let k=0;k<2;k++){const allowed=[];
 for(const r of target.residues[k]){const cs=tab.bound[k].all.find(x=>Number(x[0])===r)[1],remaining=[];for(let j=0;j<483;j++)if(BigInt(cs[j])+upper(d2,k,j)>=S&&restricted(p,r,k,j)<need.beta)remaining.push(j);
 if(remaining.length)allowed.push([r,remaining])}per.push(allowed)}
 out.push({p,d1,d2,binary_elements:need.x,area:need.B===1?1:need.B**2/2,other_elements:need.counts,per})}
 return out
}

function localizedOther(p,Aq,d,r,k,sigs,census,one,tern,odd,loc){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,qIndices=[3,5,7],tabs=[{...tern.joint,den:6561},...odd.joint];
 function pp(n,q){let v=1;while(n%q===0){n/=q;v*=q}return v}
 const H=Math.max(1,pp(d,2)/2),area=H===1?1:H*H/2,orders=qIndices.map(q=>pp(d,q)),ai=qIndices.indexOf(Aq),low=tabs[ai],N=low.den,t=loc.localized_odd.find(y=>y.q===Aq);
 const tail=ceil(BigInt(low.lower)*S,BigInt(N))-BigInt(census.survival[ai+1]),fib=(P,n)=>{const f=[0,1];for(let i=2;i<12*n;i++)f.push((f[i-1]+f[i-2])%P);return f},F=fib(p,2*Aq),qs=[3,7,23,47,769,1103,2207,3167],ff=qs.map(q=>fib(q,16));
 const good=[],caps=[];let sum=0n;for(let h=0;h<6;h++)for(let g=0;g<6;g++){if((h%3===0&&g%3===0)||Number((h%3)*(g%3)!==0)!==k)continue;const ci=6*h+g,masks=new Uint32Array(4),base=qIndices.map((q,i)=>BigInt(census.survival[i+1])+BigInt(tabs[i].cells[ci][0]-tabs[i].lower)*S/BigInt(tabs[i].den)),fine=new Map(t.phase_rows.find(x=>x[0]===ci)[1].map(([m,v])=>[m,v]));
 for(let i=0;i<2*Aq;i++)for(let j=0;j<2*Aq;j++)if((F[2*h+12*i]+F[2*g+12*j]**2)%p===r)masks[(i%2)*2+j%2]|=1<<((i%Aq)*Aq+j%Aq);
 for(let b=0;b<4;b++){let m=masks[b],count=0;while(m){m&=m-1;count++}let residual=base[ai]-ceil(BigInt(count)*S,BigInt(Aq*Aq));if(fine.has(masks[b]))residual=max(residual,BigInt(fine.get(masks[b]))*S/BigInt(N)-tail);
   if(residual<=0n){caps[4*ci+b]=null;continue}const lowD=base.slice();lowD[ai]=residual;const counts=orders.map((q,i)=>Number(ceil(BigInt(q*q)*lowD[i],S)));let need=null;
   for(let x=1;x<=5&&need===null;x++){const n=[x,...counts];for(let U=1;U<15;U++){let left=1,right=1;for(let j=0;j<4;j++)if(U>>j&1)left*=n[j];else right*=n[j];if(left>((U&1)&&x>1?2:1)&&right>4){need=x;break}}}
   caps[4*ci+b]=need;if(need!==null){sum+=ceil(BigInt(need-1)*S,BigInt(area));good[4*ci+b]=true}
 }}
 const records=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){if((h%3===0&&g%3===0)||Number((h%3)*(g%3)!==0)!==k)continue;
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(good[4*(6*h+g)+(i%2)*2+j%2])records.push(qs.map((q,u)=>(ff[u][2*h+12*i]+ff[u][2*g+12*j]**2)%q))}
 const remaining=[];let minMargin=null;for(const sig of sigs){const opt=[sig%3,Math.floor(sig/3)%7,Math.floor(sig/21)],freq=qs.slice(3).map(q=>new Uint16Array(q)),pk=[0,0,0,0,0];let n=0;
 for(const row of records){if(opt.some((x,j)=>x===row[j]))continue;n++;for(let i=0;i<5;i++){const v=++freq[i][row[i+3]];if(v>pk[i])pk[i]=v}}
 const lower=BigInt(n-pk.reduce((a,b)=>a+b,0)-1112)*S/4096n+BigInt(one.dyadic_survival[k]);const margin=16n*lower-sum;if(minMargin===null||margin<minMargin)minMargin=margin;if(16n*lower<=sum)remaining.push([sig,String(lower)])}
 return {sum_binary_upper:String(sum),minimum_margin_times_16_2_60:String(minMargin),area,eligible_binary_labels:good.filter(Boolean).length,remaining};
}

function finish181(census,one,tern,odd,k,r,sigs){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,ps=[3,7,23,47,769,1103,2207,3167],sum=a=>a.reduce((x,y)=>x+y,0);
 const F=(p,n)=>{const a=[0,1];for(let i=2;i<n;i++)a.push((a[i-1]+a[i-2])%p);return a};
 const a=F(181,180),ff=ps.map(p=>F(p,192)),tab3=tern.joint,tab5=odd.joint.find(x=>x.q===5);
 const pop=x=>{let v=0;while(x){x&=x-1;v++}return v},phases=[],records=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if((h%3===0&&g%3===0)||Number((h%3)*(g%3)!==0)!==k)continue;
  const ci=6*h+g,s3=BigInt(census.survival[1])+BigInt(tab3.cells[ci][0]-tab3.lower)*S/6561n,
   s5=BigInt(census.survival[2])+BigInt(tab5.cells[ci][0]-tab5.lower)*S/15625n,min3=Number(ceil(9n*s3,S));
  const masks=new Uint32Array(9);
  for(let i=0;i<15;i++)for(let j=0;j<15;j++)if((a[2*h+12*i]+a[2*g+12*j]**2)%181===r)masks[(i%3)*3+j%3]|=1<<((i%5)*5+j%5);
  const edge=Array(9).fill(0);let pairs=0;
  for(let i=0;i<9;i++)for(let j=0;j<i;j++){const n=(625n*s5-25n*BigInt(pop(masks[i]|masks[j]))*S);if(n>4n*S){edge[i]|=1<<j;edge[j]|=1<<i;pairs++}}
  let independent=0;for(let m=1;m<512;m++){if(pop(m)<=independent)continue;let ok=true;for(let t=0;t<9;t++)if((m>>t&1)&&(edge[t]&m)){ok=false;break}if(ok)independent=pop(m)}
  const good=independent<min3;phases.push({phase:ci,minimum_ternary_rows:min3,certified_pairs:pairs,maximum_independent:independent,good});
  if(good)for(let i=0;i<16;i++)for(let j=0;j<16;j++)records.push(ps.map((p,v)=>(ff[v][2*h+12*i]+ff[v][2*g+12*j]**2)%p))
 }
 const bounds=sigs.map(sig=>{const res=[sig%3,Math.floor(sig/3)%7,Math.floor(sig/21)],count=ps.slice(3).map(p=>new Uint16Array(p)),peaks=[0,0,0,0,0];let alive=0;
  for(const row of records){if(res.some((y,j)=>y===row[j]))continue;alive++;for(let l=0;l<5;l++){const v=++count[l][row[l+3]];if(v>peaks[l])peaks[l]=v}}
  const low=alive-sum(peaks),survivor=BigInt(low-1112)*S/4096n+BigInt(one.dyadic_survival[k]);
  if(survivor<=0n)throw Error('Unclosed 181 signature '+sig);
  return {signature:sig,first_three:res,alive,peaks,low,outside_tail_numerator:String(survivor)}
 });
 return {smaller:181,residue:r,parity:k,larger_normalized_period:1200,denominator:String(S),phases,bounds};
}

function prove(previous,census,one,tern,odd,local,weighted){
 const input=previous.admitted, tabs=[[107,12,72,3],[41,20,40,5]].map(([p,d,T,q])=>{
  const t=q===3?tern.joint:odd.joint.find(x=>x.q===q), j=q===3?1:2;
  const base={...t,survive:census.survival[j],binary:one.dyadic_survival};
  return {p:String(p),d,T,bound:conditionalBinary(p,T,q,local.localized_odd.find(v=>v.q===q),base,local.binary_prefix_lower)}
 });
 tabs.push({p:'181',d:15,T:90,bound:small181(181,census,one,tern,odd,local)});
 const conditioned=smallResidues(weighted,census,one,local,tabs,input,2**36+1);
 const comparison=conditioned.rows.map(v=>({...v,residues:v.residues.map(x=>x.map(([r])=>r))}));
 const binary=excludeOnBinary(tabs,comparison,weighted,census,one,tern,odd,local);
 const localized=[],terminal=[];
 for(const y of binary)for(let k=0;k<2;k++)for(const [r,sg] of y.per[k]){
  if(y.p==='181'){
   if(y.d2!==1200||r!==146||k!==0)throw Error('Unexpected remaining 181 input');
   terminal.push(finish181(census,one,tern,odd,k,r,sg));
  }else{
   const z=localizedOther(Number(y.p),y.p==='107'?3:5,y.d2,r,k,sg,census,one,tern,odd,local);
   if(z.remaining.length)throw Error('Unclosed local case '+JSON.stringify([y.p,y.d2,r,k,z.remaining]));
   localized.push({p:y.p,d:y.d2,parity:k,residue:r,input:sg.length,...z})
  }
 }
 if(previous.remaining!==19 || previous.admitted.length!==19)throw Error('Unexpected prior checkpoint');
 if(conditioned.rows.length!==17||terminal.length!==1||terminal[0].bounds.length!==2)throw Error('Unexpected final counts');
 return {prior_range:input,possible_initial_finite_characteristics:previous.by_small,after_small_residue_and_signature:conditioned,after_binary_only:binary,local_torus:localized,last_mixed:terminal,remaining:[]}
}

const files=["two-exception-large-residuals.json","two-exception-census.json","at-least-two-exceptional.json","coupled-ternary-towers.json","doubled-prime-power-towers.json","two-exception-localized-fibers.json","two-weighted-exceptions.mjs"];
const entries=files.map(x=>readFileSync(resolve(process.argv[2]??'.',x),'utf8'));
const expected=["ef4d510fadcae06758be5509347a2f077129f326","2e678870c4fc62fa548f3e294bf4e0251727d453","22431078ae12bdd7c370562f1140cba3807bf590","6382d103323061477b479ba2b8be90c314602245","9ee1be3627e68a60365c7a1517138b02acf87040","04315d4c6fa6137e1b47037e54ed400424375c59","38cdd9366b4fcf09af92a8bd4592814af35d31bb"];
for(let i=0;i<entries.length;i++){const b=Buffer.from(entries[i],'utf8');if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==expected[i])throw Error('Unexpected input '+files[i])}
const w=entries.pop();
console.log(JSON.stringify(prove(...entries.map(x=>JSON.parse(x)),w),null,2));
