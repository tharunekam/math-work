"use strict";
function aff(x){let r=[1n,0n],ch=([a,b],w)=>[a*w,b*w+1n],q=ch(r,BigInt(x.j)),Q=ch(x.kind==='sibling'?r:q,BigInt(x.m)),Y=ch(x.tag==='from-Q'?Q:x.tag==='from-q'?q:r,BigInt(x.w));return [q,Q,Y]}
function leaves(x){return [x.kind!=='descendant'&&x.tag!=='from-q',x.tag!=='from-Q',true]}
function leafCompanions(group, characters) {
  const marked=new Set(characters), left=new Set(), right=new Set();
  let subsets=0, intervals=0, rightOccurrences=0, screenedRight=0, leftOccurrences=0;
  for(const {names,options} of group) {
    let tips=[31n,223n,607n];
    for(const t of names){const q=BigInt(t);tips=tips.filter(x=>(q+1n)%x);tips.push(q);}
    const eligible=Array.from({length:64},()=>new Set());
    for(const row of options){
      const active=leaves(row), linear=aff(row).filter((x,i)=>active[i]);
      for(let mask=1;mask<(1<<linear.length);mask++){
        let d=1n,z=-1n;
        for(const [i,[a,b]] of linear.entries())if(mask&(1<<i)){d=d*(a-b)&63n;z*=-b;}
        for(let i=1;i<64;i+=2)if((Number(d)*i&63)===1)eligible[i].add(z);
      }
      intervals++;
    }
    const vals=[1n],has=[false];for(const t of tips){let n=vals.length;for(let i=0;i<n;i++){vals.push(vals[i]*t);has.push(has[i]||marked.has(String(t)));}}
    for(const [i,v] of vals.entries()){subsets++;const d=Number(v&63n);
      for(const z of eligible[d]){left.add(String(v*z));leftOccurrences++;}
      if(d===1){rightOccurrences++;if(has[i])screenedRight++;else right.add(String(v));}
    }
  }
  return {subsets,intervals,leftOccurrences,rightOccurrences,screenedRight,left:[...left],openRight:[...right]};
}
function makeFixedCompanion(base){
 const N=(BigInt(base)**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),cap=(N/(1n<<57n)+1n)/2n,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 const ms=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],smooth=[];for(let p=1n;p<=cap;p*=ms[3])for(let f=p;f<=cap;f*=ms[2])for(let v=f;v<=cap;v*=ms[1])for(let u=v;u<=cap;u*=ms[0])smooth.push(u);smooth.sort((x,y)=>x<y?-1:x>y?1:0);
 const cache=new Map();function verify(left,rights){let product=1n,iterations=0;for(const z of left){const d=BigInt(z);product=(product*((N-2n*d-1n)%C))%C;}
  const residue=(product+C)%C,common=gcd(residue,C),hits=[],details=[];for(const s of rights){if(cache.has(s))continue;let n=0;const d=BigInt(s),limit=cap/d;for(const u of smooth){if(u>limit)break;const H=d*u;if(H<=1n)continue;const q=2n*H-1n;n++;if(N%q===0n)hits.push([s,String(u),String(q)]);}cache.set(s,n);iterations+=n;details.push([s,n]);}
  if(common!==1n||gcd(N-1n,C)!==1n||hits.length)throw Error('fixed companion obstruction '+JSON.stringify({common:String(common),hits}));
  return {base,smoothTerms:smooth.length,atOneGcd:String(gcd(N-1n,C)),leftCount:left.length,leftProduct:String(residue),leftGcd:String(common),uncoveredRightCount:rights.length,newRight:details.length,directDivisions:iterations,counts:details};}
 return {verify,cache};
}



module.exports={aff,leaves,leafCompanions,makeFixedCompanion};
