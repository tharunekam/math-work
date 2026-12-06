function pencilQuadratics(){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function q(a,b=1n){if(Array.isArray(a))return a;if(typeof a==='string'&&a.includes('/')){const s=a.split('/');a=s[0];b=s[1]}a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]}
 function add(x,y){x=q(x);y=q(y);return q(x[0]*y[1]+x[1]*y[0],x[1]*y[1])}
 function mul(x,y){x=q(x);y=q(y);return q(x[0]*y[0],x[1]*y[1])}
 function sub(x,y){return add(x,mul(-1,y))}
 function div(x,y){y=q(y);return mul(x,q(y[1],y[0]))}
 function key(x){return String(x[0])+(x[1]===1n?'':'/'+x[1])}
 function intSqrt(n){if(n<0n)return null;if(n<2n)return n;let a=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let b=(a+n/a)>>1n;if(b>=a)return a*a===n?a:null;a=b}}
 function roots(x){x=q(x);const a=intSqrt(x[0]),b=intSqrt(x[1]);return a===null||b===null?[]:a===0n?[q(0)]:[q(a,b),q(-a,b)]}
 function clean(p){p=p.map(x=>q(x));while(p.length&&p.at(-1)[0]===0n)p.pop();return p}
 function plus(p,r){return clean(Array.from({length:Math.max(p.length,r.length)},(_,i)=>add(p[i]??0,r[i]??0)))}
 function scale(p,v){return clean(p.map(x=>mul(x,v)))}
 function times(p,r){if(!p.length||!r.length)return [];const out=Array.from({length:p.length+r.length-1},()=>q(0));for(let i=0;i<p.length;i++)for(let j=0;j<r.length;j++)out[i+j]=add(out[i+j],mul(p[i],r[j]));return clean(out)}
 function square(p){p=clean(p);if(!p.length)return true;if(p.length%2!==1)return false;const n=(p.length-1)/2,r=roots(p[2*n]);if(!r.length)return false;const answer=new Array(n+1).fill(q(0));answer[n]=r[0];for(let k=2*n-1;k>=n;k--){const known=times(answer,answer)[k]??q(0);answer[k-n]=div(sub(p[k],known),mul(2,answer[n]))}return times(answer,answer).map(key).join()===p.map(key).join()}
 const sa=['-1/2','-1/3','-1/8','-1/6','-4/9'].map(x=>q(x)),sb=['-1/2','0','-3/8','-1/6','-4/9'].map(x=>q(x)),H=new Map();
 function keep(p){p=clean(p);if(p.length>1&&p.at(-1)[0]>0n)H.set(p.map(key).join(','),p)}
 function inter(rs,ys){let out=[];
 for(let i=0;i<rs.length;i++){let t=clean([ys[i]]);for(let j=0;j<rs.length;j++)if(i!==j)t=scale(times(t,[mul(-1,rs[j]),1]),div(1,sub(rs[i],rs[j])));out=plus(out,t)}return out}
 for(const [S,B] of [[sa,false],[sb,true]])for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
 const xs=[S[i],S[j]],ys=xs.map(r=>div(-1,B?add(1,mul(3,r)):r));keep(inter(xs,ys))
 }
 for(let i=0;i<sa.length;i++)for(let j=i+1;j<sa.length;j++)for(let k=j+1;k<sa.length;k++){
 const xs=[sa[i],sa[j],sa[k]];keep(inter(xs,xs.map(r=>div(-1,r))))
 }
 function fromK(r,k){const A=times([1,div(-1,r)],times([1,k],[1,k]));keep(A.slice(1))}
 for(const r of sa)for(const s of sb){
 if(key(r)===key(s)){if(key(r)==='-1/2')fromK(r,q(12));continue}
 if(s[0]===0n){fromK(r,div(sub(div(1,r),1),2));continue}
 const rhs=div(add(1,mul(2,s)),mul(add(1,mul(3,s)),sub(1,div(s,r))));
 for(const v of roots(rhs))fromK(r,div(sub(v,1),s))
 }
function evalP(p,v){let y=q(0);for(let i=p.length-1;i>=0;i--)y=add(mul(y,v),p[i]);return y}
 function remP(a,b){a=clean(a);b=clean(b);while(a.length>=b.length&&a.length){const z=a.length-b.length,c=div(a.at(-1),b.at(-1));a=plus(a,Array(z).fill(q(0)).concat(scale(b,mul(-1,c))))}return a}
 function gcdP(a,b){a=clean(a);b=clean(b);while(b.length)[a,b]=[b,remP(a,b)];return a.length?scale(a,div(1,a.at(-1))):[]}
 function shift(p,k){let w=[];for(let i=p.length-1;i>=0;i--)w=plus([p[i]],times(w,[k,1]));return w}
 function squareEquations(P){const [b0,b1,b2,b3,b4]=Array.from({length:5},(_,i)=>P[i]??q(0));const R=sub(mul(4,mul(b4,b2)),mul(b3,b3));return [sub(mul(8,mul(mul(b4,b4),b1)),mul(b3,R)),sub(mul(64,mul(mul(b4,b4),mul(b4,b0))),mul(R,R))]}
 const degData=[];
 for(const [first,S,T,z0,e,second] of [[0,sa,sb,q(0),1,[1,3]],[1,sb,sa,q('-1/3'),3,[0,1]]]){
 for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let a=j+1;a<S.length;a++)for(let b=a+1;b<S.length;b++){
 const rs=[S[i],S[j],S[a],S[b]];keep(inter(rs,rs.map(r=>div(-1,mul(e,sub(r,z0))))))}
 for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
 const r=S[i],s=S[j],P=times([1,div(-1,sub(r,z0))],[1,div(-1,sub(s,z0))]);
 function get(k){const A=times(P,times([1,k],[1,k]));return shift(scale(A.slice(1),div(1,e)),mul(-1,z0))}
 for(const a of T){const v=sub(a,z0),den=evalP(P,v);if(!den[0])continue;
 if(!v[0]){const w=div(-1,evalP(second,a)),k=div(sub(mul(e,w),P[1]),2);keep(get(k));continue}
 const b=evalP(second,a);if(!b[0])throw Error('Invalid candidate');
 const target=div(sub(1,div(mul(e,v),b)),den);
 for(const root of roots(target))keep(get(div(sub(root,1),v)))
 }
 const xs=Array.from({length:10},(_,i)=>q(i)),eqs=xs.map(k=>squareEquations(plus([1],times(second,get(k)))));
 const poly=eqs[0].map((_,index)=>inter(xs,eqs.map(v=>v[index])));let g=gcdP(...poly);
 while(g.length>1&&g[0][0]===0n)g=g.slice(1);
 degData.push([first,i,j,g.map(key)]);let ks=[];
 if(g.length===2)ks=[div(mul(-1,g[0]),g[1])];
 else if(g.length===3){for(const d of roots(sub(mul(g[1],g[1]),mul(4,mul(g[2],g[0])))))ks.push(div(sub(d,g[1]),mul(2,g[2])))}
 else if(g.length!==1)throw Error('Unresolved gcd '+JSON.stringify(g.map(key)));
 for(const k of ks)keep(get(k))
 }}
 function quotient(a,b){const res=[];a=clean(a);while(a.length>=b.length){const n=a.length-b.length,c=div(a.at(-1),b.at(-1));res[n]=c;a=plus(a,Array(n).fill(q(0)).concat(scale(b,mul(-1,c))))}if(a.length)throw Error('Inexact linear division');return clean(Array.from(res,x=>x??q(0)))}
 const quarticLog=[];
 function solveQuartic(get,factor,z0,tag){
 const xs=Array.from({length:10},(_,i)=>q(i)),eqs=xs.map(k=>squareEquations(quotient(plus([1],times(factor,get(k))),[mul(-1,z0),1])));
 const polys=eqs[0].map((_,ii)=>inter(xs,eqs.map(v=>v[ii])));let g=gcdP(...polys);
 if(!g.length)throw Error('Infinite parameter for '+tag);
 while(g.length>1&&g[0][0]===0n){keep(get(q(0)));g=g.slice(1)}
 const degrees=g.length-1;let ks=[];
 if(g.length===2)ks=[div(mul(-1,g[0]),g[1])];
 else if(g.length===3){for(const d of roots(sub(mul(g[1],g[1]),mul(4,mul(g[2],g[0])))))ks.push(div(sub(d,g[1]),mul(2,g[2])))}
 else if(g.length!==1)throw Error('High-degree gcd '+tag+' '+JSON.stringify(g.map(key)));
 for(const k of ks)keep(get(k));quarticLog.push([tag,degrees,ks.map(key)])
 }
 for(const [first,S,T,z0,e,second] of [[0,sa,sb,q(0),1,[1,3]],[1,sb,sa,q('-1/3'),3,[0,1]]]){
 keep(inter(S,S.map(r=>div(-1,mul(e,sub(r,z0))))));
 for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let z=j+1;z<S.length;z++){
 const rs=[S[i],S[j],S[z]],P=rs.reduce((out,r)=>times(out,[1,div(-1,sub(r,z0))]),[1]);
 function get(k){return shift(scale(times(P,times([1,k],[1,k])).slice(1),div(1,e)),mul(-1,z0))}
 for(const a of T){const v=sub(a,z0),den=evalP(P,v);
 if(!den[0]){if(key(a)==='-1/2')solveQuartic(get,second,a,'three-one-'+[first,i,j,z]);continue}
 if(!v[0]){const w=div(-1,evalP(second,a)),k=div(sub(mul(e,w),P[1]),2);keep(get(k));continue}
 const target=div(sub(1,div(mul(e,v),evalP(second,a))),den);
 for(const root of roots(target))keep(get(div(sub(root,1),v)))
 }}}
 for(const r of sa)for(const s of sb){if(key(r)===key(s))continue;
 const P=[1,div(-1,r)];
 let lines=[];
 if(!s[0])lines.push([div(sub(div(1,r),1),2),q(0)]);
 else {const target=div(sub(1,div(s,evalP([1,3],s))),evalP(P,s));for(const z of roots(target))lines.push([div(sub(z,1),s),mul(-1,s)])}
 for(const [c,b] of lines){
 function get(k){const U=[1,add(c,mul(b,k)),k];return times(P,times(U,U)).slice(1)}
 solveQuartic(get,[1,3],s,'one-one-'+[key(r),key(s),key(c)])
 }}
 // The common singleton support is handled in all degrees by the Laurent-unit argument.
 const out=[];for(const [label,h] of H){const f=[ [0,1],[1,3],[1,12,24]].reduce((p,A)=>times(p,plus([1],times(A,h))),[1]);for(const [id,D] of [['1',[1]],['L',[1,6]],['M',[4,9]],['LM',[4,33,54]]])if(square(times(f,D)))out.push([label,id])}
 return {candidates:H.size,degData,quarticLog,accepted:out,positive:[...H.keys()]}
}

function evaluateMarkedCandidates(candidates) {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
  function isSquare(n){
    if(n<0n)return false;if(n<2n)return true;
    let x=1n<<BigInt((n.toString(2).length+1)>>1);
    for(;;){const y=(x+n/x)/2n;if(y>=x)return x*x===n;x=y}
  }
  const winners=[],witnesses=[];
  for(const candidate of candidates){
    const coeff=candidate.split(',').map(entry=>{
      const parts=entry.split('/');return [BigInt(parts[0]),BigInt(parts[1]??'1')];
    });
    let den=1n;for(const [,q] of coeff)den=den/gcd(den,q)*q;
    const numer=coeff.map(([p,q])=>p*(den/q));
    const dead=[null,null,null,null];
    for(let n=1n;n<=30n;n++){
      const h=numer.reduceRight((v,c)=>v*n+c,0n);
      const p=(den+n*h)*(den+(3n*n+1n)*h)*(den+(24n*n*n+12n*n+1n)*h);
      const L=6n*n+1n,M=9n*n+4n;
      for(const [i,d] of [1n,L,M,L*M].entries())
        if(dead[i]===null&&!isSquare(den*p*d))dead[i]=Number(n);
    }
    const flags=dead.map((v,i)=>v===null?i:-1).filter(i=>i>=0);
    if(flags.length)winners.push([candidate,flags]);
    witnesses.push(dead);
  }
  return {winners,witnesses};
}

const exact=pencilQuadratics();
const pointwise=evaluateMarkedCandidates(exact.positive);
if(exact.candidates!==110||JSON.stringify(exact.accepted)!==JSON.stringify([['26,192,288','1']])) throw Error('Unexpected polynomial classification');
if(JSON.stringify(pointwise.winners)!==JSON.stringify([['26,192,288',[0]]])) throw Error('Independent evaluation disagrees');
if(pointwise.witnesses.some(row=>row.some(n=>n!==null&&n>2))) throw Error('Missing small witness');
console.log({candidates:exact.candidates,accepted:exact.accepted,oneParameterQuarticTests:exact.quarticLog.length});
