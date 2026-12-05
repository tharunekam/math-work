function gcdB(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
function lcmB(a,b){return a/gcdB(a,b)*b}
class Fraction{
 constructor(a=0n,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b}let d=gcdB(a,b);this.a=a/d;this.b=b/d}
 add(y){return new Fraction(this.a*y.b+y.a*this.b,this.b*y.b)}
 neg(){return new Fraction(-this.a,this.b)}
 mul(y){return new Fraction(this.a*y.a,this.b*y.b)}
 div(y){return this.mul(new Fraction(y.b,y.a))}
 toString(){return this.b===1n?String(this.a):this.a+'/'+this.b}
}
const fr=a=>new Fraction(a),z=fr(0),one=fr(1);
function trim(p){while(p.length&&!p.at(-1).a)p.pop();return p}
function pa(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||z).add(b[i]||z)))}
function ps(a,b){return pa(a,b.map(v=>v.neg()))}
function pm(a,b){let out=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){out[i+j]=(out[i+j]||z).add(a[i].mul(b[j]))}return trim(out)}
function ts(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>ps(a[i]||[],b[i]||[]))}
function tm(a,b){let out=Array.from({length:a.length+b.length-1},()=>[]);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){out[i+j]=pa(out[i+j],pm(a[i],b[j]))}return out}
function scalar(a){return a.map(q=>[fr(q)])}
function bump(a){let s=a.slice();s[0]=pa(s[0],[one]);return s}
function shifted(mark){let x=mark.slice();x[0]=pa(x[0],[z,one]);return x}
function series(mark){
 let x=shifted(mark),f=tm(tm(bump(x),bump(tm(scalar([7,12]),x))),bump(tm(scalar([8,19,12]),x)));
 let n=(f.length-1)/2,q=Array.from({length:n+1},()=>[]);
 let root=BigInt(Math.round(Math.sqrt(Number(f[2*n][0].a))));if(root*root!==f[2*n][0].a)throw Error('not a square');
 q[n]=[fr(root)];
 for(let l=n-1;l>=0;l--){
   const partial=tm(q,q)[n+l];
   q[l]=ps(f[n+l],partial).map(v=>v.div(fr(2n*root)));
 }
 let remainder=ts(f,tm(q,q));
 while(remainder.length&&remainder.at(-1).length===0)remainder.pop();
 return {f,q,remainder,n};
}
function pellMarks(){
 return [scalar([0,1]),scalar([1,4]),tm(scalar([5,20,16]),scalar([24,157,276,144]))];
}
const abs=u=>new Fraction(u.a<0n?-u.a:u.a,u.b);
const compare=(u,v)=>u.a*v.b-u.b*v.a;
const sumabs=p=>p.reduce((s,a)=>s.add(abs(a)),z);
function pv(p,u){return p.reduceRight((s,a)=>s.mul(fr(u)).add(a),z)}
function ceiling(a){return (a.a+a.b-1n)/a.b}
const Dbound=(p)=>p.reduce((a,b)=>lcmB(a,b.b),1n);
function gapCertificate(mark){
  const {q,remainder,n}=series(mark), lead=remainder.at(-1),d=lead.length-1;
  if(remainder.length!==n)throw Error('degree');
  let c=abs(lead[d]).div(fr(2n**BigInt(d+1)));
  if(compare(sumabs(lead.slice(0,-1)),abs(lead[d]).mul(fr(64)))>0)throw Error('128 does not dominate');
  for(let k=-127;k<=127;k++)if(k){
    let v=abs(pv(lead,k)).div(fr(BigInt(1+Math.abs(k))**BigInt(d)));
    if(!v.a)throw Error('zero leading coefficient');
    if(compare(v,c)<0)c=v;
  }
  const Q0=q[n][0],D=Dbound(q.flat());
  let SQ=sumabs(q.slice(0,-1).flat()),SR=sumabs(remainder.flat()),SRsmall=sumabs(remainder.slice(0,-1).flat());
  for(let j=0;j<n;j++)if(q[j].length-1>n-j||remainder[j].length-1>d+n-1-j)throw Error('degree bounds');
  let k1=ceiling(SQ.mul(fr(2)).div(Q0)),k2=ceiling(SRsmall.mul(fr(2)).div(c)),k3=ceiling(SR.mul(fr(2n*D)).div(Q0));
  return {n,d,D:String(D),leading_lower:c.toString(),lead_sum:sumabs(lead).toString(),SQ:SQ.toString(),SR:SR.toString(),SRsmall:SRsmall.toString(),k1:String(k1),k2:String(k2),k3:String(k3)};
}const zeroPair=[z,z],onePair=[one,z];
function plusK(a,b){return [a[0].add(b[0]),a[1].add(b[1])]}
function negK(a){return a.map(v=>v.neg())}
function timesK(a,b){return [a[0].mul(b[0]).add(fr(33).mul(a[1]).mul(b[1])),a[0].mul(b[1]).add(a[1].mul(b[0]))]}
function inverseK(a){const n=a[0].mul(a[0]).add(fr(-33).mul(a[1]).mul(a[1]));return [a[0].div(n),a[1].neg().div(n)]}
function scaleK(a,s){return a.map(x=>x.mul(s))}
function kp(a,b=0){return [fr(a),fr(b)]}
function addPoly(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,j)=>plusK(a[j]||zeroPair,b[j]||zeroPair))}
function negPoly(a){return a.map(negK)}
function mulPoly(a,b){if(!a.length||!b.length)return [];let o=Array.from({length:a.length+b.length-1},()=>zeroPair);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)o[i+j]=plusK(o[i+j],timesK(a[i],b[j]));return o}
function addSeries(a,b,n){return Array.from({length:n},(_,j)=>addPoly(a[j]||[],b[j]||[]))}
function mulSeries(a,b,n){let res=Array.from({length:n},()=>[]);for(let i=0;i<a.length;i++)for(let j=0;j<b.length&&i+j<n;j++)res[i+j]=addPoly(res[i+j],mulPoly(a[i],b[j]));return res}
function sqrtSeries(f,y0,n){
 const y=[[y0]],den=inverseK(scaleK(y0,fr(2)));
 for(let j=1;j<n;j++){const cross=mulSeries(y,y,j+1)[j];y[j]=addPoly(f[j]||[],negPoly(cross)).map(v=>timesK(v,den))}
 return y;
}
function conicGap(){
 const n=5;const s=sqrtSeries([[[fr(33),z]],[[fr(46),z]],[[fr(17),z]]],kp(0,1),n);
 const j=addSeries([[[fr(21),z]],[[fr(13),z],[fr(2),z]]],s.map(p=>p.map(v=>scaleK(v,fr(3)))),n).map(p=>p.map(v=>scaleK(v,new Fraction(1,2))));
 const ins=mulSeries(addSeries(j,[[],[onePair]],n),mulSeries(addSeries(mulSeries([[kp(12)],[kp(7)]],j,n),[[],[],[onePair]],n),addSeries(mulSeries([[kp(12)],[kp(19)],[kp(8)]],j,n),[[],[],[],[onePair]],n),n),n);
 const rt=scaleK(kp(3,1),new Fraction(1,2));
 const y0=scaleK(timesK(timesK(rt,rt),rt),fr(12));
 let y=sqrtSeries(ins,y0,n);
 const polar=[];
 for(let k=0;k<3;k++){
   let coeff=y[k];
   polar.push(coeff);
   for(let h=k+1;h<n;h++){
     y[h]=addPoly(y[h],negPoly(coeff.map(t=>scaleK(s[h-k][0],t[1]))));
   }
 }
 const show=v=>v.map(w=>w.toString());
 return {polar:polar.map(pp=>pp.map(show)),alpha:y[3].map(show),tail:y[4].map(show)};
}

console.log(JSON.stringify({polynomial:pellMarks().map(gapCertificate),conjugate:conicGap()},null,2));
