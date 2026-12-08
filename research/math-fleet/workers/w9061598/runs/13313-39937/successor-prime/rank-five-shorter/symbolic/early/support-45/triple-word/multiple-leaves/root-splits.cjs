"use strict";
function aff(x){let r=[1n,0n],ch=([a,b],w)=>[a*w,b*w+1n],q=ch(r,BigInt(x.j)),Q=ch(x.kind==='sibling'?r:q,BigInt(x.m)),Y=ch(x.tag==='from-Q'?Q:x.tag==='from-q'?q:r,BigInt(x.w));return [q,Q,Y]}
function leaves(x){return [x.kind!=='descendant'&&x.tag!=='from-q',x.tag!=='from-Q',true]}
function activeSplits(names,row){
  let tips=[31n,223n,607n];for(const n of names){const q=BigInt(n);tips=tips.filter(v=>(q+1n)%v);tips.push(q);}
  const linear=aff(row).filter((_,i)=>leaves(row)[i]);
  const v=[1n],dy=[1],m13=[1],m3=[1];for(const q of tips){const n=v.length;for(let k=0;k<n;k++){v.push(v[k]*q);dy.push(dy[k]*Number(q%1024n)&1023);m13.push(m13[k]*Number(q%13n)%13);m3.push(m3[k]*Number(q%3n)%3);}}
  const idx=Array.from({length:1024},()=>[]),idx64=Array.from({length:64},()=>[]);for(let i=0;i<v.length;i++){idx[dy[i]].push(i);idx64[dy[i]&63].push(i);}
  const inv=x=>{let u=1;for(let i=0;i<5;i++)u=u*(2-x*u)&1023;return u;};
  const power=[1,4,3,12,9,10],filter=new Map();
  function marks13(a,b){let key=a*13+b;if(filter.has(key))return filter.get(key);
    let flags=0;for(let f=0;f<=11;f++)for(let s=0;s<=Math.min(5,f);s++){const p=(2*a*power[s]+12)%13,q=(2*b*power[(f-s)%6]+12)%13;if(p*q%13===1){flags|=1<<f;break;}}
    filter.set(key,flags);return flags;
  }
  const red=new Map();function group(mask){let a=1n,b=1n,c=1n,count=0;
    for(const [i,[s,d]] of linear.entries())if(mask&(1<<i)){a=a*(s-d)%1024n;b=b*(s-d)%13n;c*=s;count++;if((s*13313n-d)%3n!==1n||s<=d)throw Error('affine bounds');}
    return [Number(a),Number(b),c,count];}
  const maskLimit=1<<linear.length;
  for(let lt=1;lt<maskLimit;lt++)for(let rt=lt+1;rt<maskLimit;rt++){
    if(lt&rt)continue;
    const [a,u,j,e]=group(lt),[b,w,m,f]=group(rt),hmap=new Map();let hits=0,gate=0;
    for(const i of idx64[inv(a)&63]){const need=(2-a*dy[i])*inv(b)&1023;if((b*need&63)!==1)throw Error('dyadic correction');
      for(const k of idx[need]){if(k&i)continue;hits++;const key=i|k,s=marks13(u*m13[i]%13,w*m13[k]%13);
        if(s){gate++;hmap.set(key,(hmap.get(key)||0)|s);}}}
    red.set(lt+'/'+rt,{leftMask:lt,rightMask:rt,used:e+f,leading:String(4n*j*m),dyadic:hits,mod13:gate,entries:[...hmap].map(([k,s])=>({D:String(v[k]),fc:s,mod3:m3[k]}))});
  }
  return [...red.values()];
}
function fixedRoots(inputs){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),fixed=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
 function lower(arr,x){let a=0,b=arr.length;while(a<b){let m=(a+b)>>1;if(arr[m].u<x)a=m+1;else b=m}return a;}
 function root(n,e){let x=1n<<BigInt(Math.ceil(n.toString(2).length/e)),E=BigInt(e);for(;;){let y=((E-1n)*x+n/x**(E-1n))/E;if(y>=x)return x;x=y;}}
 let stats=[];
 for(const b of fixed.slice(0,2)){
  const N=(b**64n+1n)/2n,cap=N/(1n<<104n),marks=[];
  for(let z=1n;z<=cap;z*=fixed[3])for(let f=z,k=0;f<=cap;f*=fixed[2],k++)for(let y=f;y<=cap;y*=fixed[1])for(let x=y;x<=cap;x*=fixed[0])marks.push({u:x,f:k});
  marks.sort((a,b)=>a.u<b.u?-1:1);let tested=0,step13=0,brackets=0,congruent=0,divisions=0,hits=[];
  for(const {row,splits} of inputs){const lo=13313n+39936n*BigInt(row.firstK),hi=13313n+39936n*BigInt(row.lastK);
   for(const s of splits){if(!s.entries.length)continue;const lead=BigInt(s.leading);
    for(let e=s.used;;e++){let min=N/(lead*hi**BigInt(e))+1n,max=N/(lead*(lo-1n)**BigInt(e));if(!max)break;
     for(const v of s.entries){const D=BigInt(v.D),first=lower(marks,(min+D-1n)/D),end=lower(marks,max/D+1n);tested+=end-first;
      for(let i=first;i<end;i++){const {u,f}=marks[i],j=f<6?f:6+(f-6)%6;if(!(v.fc&(1<<j)))continue;step13++;
       if(Number(u%3n)*v.mod3%3!==((e-s.used)%2?2:1))continue;brackets++;
       const limit=N/(lead*D*u),q=root(limit,e)+1n;if(q%39936n!==13313n)continue;congruent++;
       if(q<lo||q>hi)continue;divisions++;if(C%q===0n)hits.push([row.i,row.k,s.leftMask,s.rightMask,String(q)]);}}}}}
  stats.push({base:String(b),tested,step13,brackets,congruent,divisions,hits});}
 return stats;
}

module.exports={activeSplits,fixedRoots};
