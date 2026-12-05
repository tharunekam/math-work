// Ternary row reduction with independently checkable coefficients on the
// original thirteen-point host columns. All projective coordinates are explicit.
export function incidenceSpan(projectiveAxes) {
 const index=new Map(projectiveAxes.map((p,i)=>[p,i])),n=projectiveAxes.length,bits=projectiveAxes.map((_,i)=>1n<<BigInt(i)),pivots=Array(n).fill(null),accepted=[];
 const full=(1n<<BigInt(n))-1n;
 function reduce(a,b,install) {
   const operations=[];
   for(let j=0;j<n;j++) {
     const u=!!(a&bits[j]),v=!!(b&bits[j]);if(!u&&!v)continue;
     const value=u?1:2,R=pivots[j];if(!R){
       if(!install)return null;
       const normalized=value===1?[a,b]:[b,a],i=accepted.length;
       pivots[j]={p:normalized[0],q:normalized[1],i};accepted.push({host:install,scale:value,operations});return true;
     }
     const c=value===1?R.q:R.p,d=value===1?R.p:R.q,x=~(a|b),y=~(c|d);
     [a,b]=[(x&c)|(a&y)|(b&d),(x&d)|(b&y)|(a&c)];operations.push([R.i,value]);
   }
   return install?false:operations;
 }
 return {insert(H){if(H.space.length!==13||new Set(H.space).size!==13)throw Error('invalid signed host');let m=0n;for(const p of H.space)m|=bits[index.get(p)];return reduce(m,0n,H);},
  rank(){return accepted.length;},
  solution(target=null){
    let left=full,right=0n;if(target){if(target.length!==n)throw Error('wrong target shape');left=0n;for(let i=0;i<n;i++){const v=target[i]%3;if(v===1)left|=bits[i];if(v===2)right|=bits[i];}}
    const v=reduce(left,right,null);if(!v)return null;
    const coeff=new Uint8Array(accepted.length);for(const[i,x]of v)coeff[i]=x;
    const terms=[];for(let i=accepted.length-1;i>=0;i--){const x=coeff[i];if(!x)continue;const R=accepted[i],weight=x*R.scale%3;terms.push({coefficient:weight,host:R.host});
     for(const[j,b]of R.operations)coeff[j]=(coeff[j]+(3-weight)*b)%3;
    }
    const counts=new Uint16Array(n);for(const t of terms)for(const p of t.host.space)counts[index.get(p)]+=t.coefficient;
    if(counts.some((q,i)=>q%3!==(target?target[i]%3:1)))throw Error('reconstructed original host columns fail the target');
    return terms;
  }};
}
export function sampledNonNativeHosts(g,local,required,catalogue,fixed,possible,limit,visit) {
 const {n,add,rep,opp,sub,lineKey}=g,{dirs,lines,long,models}=local,{one,two}=required,pow=[1,3,9,27,81,243,729],ranges=[];
 const point=(i,p)=>3*catalogue.rows[i].reduce((a,b)=>3*a+b,0)+(catalogue.phases[i]+p)%3,blocked=new Set(),fixedMap=new Map(fixed.cells);
 for(const[i,j,k]of catalogue.specification){const x=point(i,0),y=point(j,0),z=point(k,1);for(const v of[rep[sub(x,y)],rep[sub(y,z)],rep[sub(x,z)],rep[add(x,add(y,z))]])blocked.add(v);}
 let index=0;for(let p=0;p<5;p++)for(let q=p+1;q<6;q++)for(let r=q+1;r<7;r++){const P=[p,q,r],free=[];for(let i=0;i<3;i++)for(let j=P[i]+1;j<7;j++)if(!P.includes(j))free.push([i,pow[j]]);const end=index+3**free.length;ranges.push([index,end,P.map(x=>pow[x]),free]);index=end;}
 if(index!==925771)throw Error('RREF enumeration bound');
 const V=new Uint16Array(27),axis=new Uint16Array(13),at=new Uint16Array(n),needs=new Int16Array(13),ok=new Uint8Array(13*27),signs=new Uint8Array(long.length),seen=new Set;
 const present=(d,t)=>{const k=n*d+t;return !!(possible[k>>3]&(1<<(k&7)));};
 let kept=0;
 for(let visitNo=0;visitNo<limit;visitNo++){
   const k=(7919+visitNo*262147)%925771;if(seen.has(k))throw Error('overlapping candidate samples');seen.add(k);
   const [start,,base,free]=ranges.find(r=>k>=r[0]&&k<r[1]);let v=k-start;const H=base.slice();
   for(const[j,d]of free){H[j]+=(v%3)*d;v=v/3|0;}
   for(let j=1;j<27;j++){const ix=j%3?0:j%9?1:2;V[j]=add(V[j-pow[ix]],H[ix]);}
   let killed=false,intersections=0;
   for(let j=0;j<13;j++){const a=rep[V[dirs[j]]];if(blocked.has(a)||(fixedMap.has(a)&&fixedMap.get(a)!==0)){killed=true;break;}if(fixedMap.has(a))intersections++;
    axis[j]=a;at[a]=j;needs[j]=one[a];}
   if(killed||intersections>1)continue;
   for(const L of lines){const R=two.get(lineKey(V[L[0]],V[L[1]]));if(!R)continue;
    for(const[d,t]of R){const j=at[d];if(t<0||needs[j]!==-1&&needs[j]!==t){killed=true;break;}needs[j]=t;}
    if(killed)break;
   }if(killed)continue;
   let allowedShort=0;for(let j=0;j<13;j++){for(let z=0;z<27;z++)ok[j*27+z]=+(needs[j]===-1||needs[j]===V[z])*+present(axis[j],V[z]);if(ok[j*27])allowedShort|=1<<j;}
   for(let i=0;i<long.length;i++){const {hole,axes:[a,b,c]}=long[i],m=opp[hole];signs[i]=(ok[27*a+hole]&ok[27*b+hole]&ok[27*c+hole])|((ok[27*a+m]&ok[27*b+m]&ok[27*c+m])<<1);}
   const model=models.find(([a,b,c,S])=>(S&allowedShort)===S&&signs[a]&&signs[b]&&signs[c]);if(!model)continue;
   const data=new Int16Array(13);for(const x of model.slice(0,3)){const l=long[x],h=signs[x]&1?l.hole:opp[l.hole];for(const a of l.axes)data[a]=V[h];}
   const cells=Array.from(axis,(d,i)=>[d,data[i]]).sort((a,b)=>a[0]-b[0]);
   kept++;if(visit({rref:k,basis:H,space:cells.map(p=>p[0]),cells}))return {attempted:visitNo+1,individually_admissible:kept,ended_early:true};
 }
 return {attempted:limit,individually_admissible:kept,ended_early:false};
}

export function restrictionsRank(hostAxes,forbidden) {
 const n=forbidden.length,lookup=new Map(forbidden.map((q,i)=>[q,i])),basis=Array(n).fill(null);
 let rank=0;
 for(const H of hostAxes){const x=new Uint8Array(n);for(const a of H)if(lookup.has(a))x[lookup.get(a)]=1;
  for(let c=0;c<n;c++){const v=x[c];if(!v)continue;
   if(!basis[c]){if(v===2)for(let j=c;j<n;j++)x[j]=(2*x[j])%3;basis[c]=x;rank++;break;}
   const b=basis[c];for(let j=c;j<n;j++)x[j]=(x[j]+(3-v)*b[j])%3;
  }
 }return rank;
}
