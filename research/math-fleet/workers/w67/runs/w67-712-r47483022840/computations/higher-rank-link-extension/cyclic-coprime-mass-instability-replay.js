function replay(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const fac=n=>{let z=1n;for(let i=2;i<=n;i++)z*=BigInt(i);return z};
  const patterns=m=>{let out=[];const r=m+1;function rec(a,s){if(a.length===m){if(s===r)out.push([a,fac(r)/a.reduce((p,z)=>p*fac(z),1n)]);return}for(let i=0;i<=r-s;i++){if(s+i>=a.length+2)rec([...a,i],s+i)}}rec([],0);return out};
  const stats=(m,v)=>{let q=v.length, C=d=>v.reduce((s,x,i)=>s+BigInt(x)*BigInt(v[(i+d)%q]),0n);let W=v.reduce((s,x,i)=>{let w=0n;for(let j=0;j<m;j++)w+=BigInt(v[(i+j)%q]);return s+w*w},0n);let D=BigInt((m-1)*(m-3))*C(0)-2n*C(m);for(let d=1;d<=m-2;d++)D+=2n*C(d);return {W,D}};
  const pair=(m,q)=>Array.from({length:q},(_,i)=>i<Math.floor(q/m)*m?(i%m===0?1:i%m===1?-1:0):0);
  const alternating=q=>Array.from({length:q},(_,i)=>i===q-1?0:i%2?-1:1);
  let pairChecks=0,alternateChecks=0,secondChecks=0,windowPatterns=0;
  for(let m=5;m<=24;m++)for(let a=1;a<=8;a++)for(let b=1;b<m;b++){
    let q=a*m+b,v=pair(m,q),{W,D}=stats(m,v);
    assert(v.reduce((s,x)=>s+x,0)===0,"sum");
    assert(W===2n&&D===BigInt(2*a*((m-1)*(m-3)-3)+4+2*(b===1?1:0)),"pair identity");
    pairChecks++;
  }
  for(let q=5;q<=201;q+=2){let {W,D}=stats(4,alternating(q));assert(W===4n&&D===BigInt(q+9),"alternating identity");alternateChecks++}
  // Direct coefficient extraction from every canonical occupancy, independent of the Gram formula.
  for(let m=4;m<=7;m++){let r=m+1, pats=patterns(m);for(let q=m+1;q<=m+7;q++){
    let v=m===4&&q%2?alternating(q):pair(m,q);
    let p2=0n,a2=0n;
    for(let j=0;j<q;j++){
      for(let [a,c] of pats){let s=0n,t=0n;for(let i=0;i<m;i++){let w=BigInt(v[(j+i)%q]);s+=BigInt(a[i])*w;t+=BigInt(a[i])*w*w}p2+=c*(s*s-t)/2n;windowPatterns++}
      let z=BigInt(v[j]),tail=-BigInt(v[(j+m)%q]);for(let d=1;d<=m-2;d++)tail+=BigInt(v[(j+d)%q]);
      a2+=BigInt(m*(m-1)/2*(m-3))*z*z+BigInt(m)*z*tail;
    }
    let {W,D}=stats(m,v);assert(2n*p2===BigInt(r*m)*BigInt(m)**BigInt(m-2)*W,"P Hessian");
    assert(2n*a2===BigInt(m)*D,"edit Hessian");secondChecks++;
  }}
  function exact(m,v,scale){let q=v.length,r=m+1,n=v.map(x=>BigInt(scale+x)),P=0n,A=0n,pats=patterns(m);assert(n.every(x=>x>0n)&&v.reduce((s,x)=>s+x,0)===0,"mass");
    for(let j=0;j<q;j++){for(let [a,c] of pats)P+=a.reduce((p,x,i)=>p*n[(j+i)%q]**BigInt(x),c);
      let tail=-n[(j+m)%q];for(let d=1;d<=m-2;d++)tail+=n[(j+d)%q];A+=n[j]**BigInt(m)*tail;
    }
    let F=P-BigInt(r)*A,den=BigInt(q*scale)**BigInt(r),base=BigInt(q)*(BigInt(m)**BigInt(m)-BigInt(r*(m-3)))*BigInt(scale)**BigInt(r);
    return {m,q,scale,missing_numerator:String(F),denominator:String(den),balanced_missing_numerator:String(base),improvement_numerator:String(base-F),lower_numerator:String(den-F)};
  }
  let v=[22,-20,19,-18,17,-16,14,-12,9,-7,4,-1,-1,4,-7,9,-12,14,-16,17,-18,19,-20],s=stats(4,v);
  assert(s.W===362n&&s.D===5838n,"q23 certificate");
  let ex=exact(4,v,200);assert(ex.improvement_numerator==="1198034655","q23 positive exact gain");
  // Verify the universal rational step on a rank-five and rank-six instance.
  let quantitative=[];
  for(let [m,q,w] of [[4,57,alternating(57)],[5,126,pair(5,126)]]){
    let {W,D}=stats(m,w),r=m+1,H=BigInt(r*m)*(D-BigInt(m)**BigInt(m-2)*W)/2n,B=BigInt(q)*(BigInt(m)**BigInt(m)+BigInt(r*(m-1)))*2n**BigInt(r);
    assert(H>0n,"negative second variation");
    // t=H/(2B) is realized by integral masses 2B+H*v; scale w by H.
    assert(H<=B,"step <= 1/2");
    let z=exact(m,w.map(x=>Number(H)*x),Number(2n*B));
    assert(BigInt(z.improvement_numerator)>0n,"explicit step gain");
    assert(2n*BigInt(z.improvement_numerator)>=H**3n*(2n*B)**BigInt(r-2),"quantitative bound");
    quantitative.push({...z,H:String(H),B:String(B)});
  }
  return {pairChecks,alternateChecks,secondChecks,windowPatterns,rankFiveQ23:ex,quantitative,allPassed:true};
}
console.log(JSON.stringify(replay(),null,2));
