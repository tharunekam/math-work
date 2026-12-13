function run(){
 const pools=[[5,13,17,29],[13,17,29,37],[17,29,37,41],[29,37,41,53],[29,41,61,89],[37,53,73,97],[29,73,137,241],[41,89,197,397],[101,109,113,137],[29,37,41,53,61,73],[29,41,53,73,97,109],[29,37,53,89,137,197]];
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b;
 const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 function gamma(p){for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("prime")}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function words(b,q){let A=[],B=[];function rec(w,h){if(w.length===2*b){(h?B:A).push(w);return}for(let i=0;i<q;i++)for(let e=0;e<2;e++)rec([...w,i+e,i],h^e)}rec([],0);return [A,B]}
 function sig(d){let s=[];for(let j=0;j<d.length;j++)if(d[j])s.push(j);if(s.length===1)return "1";if(s.length===2)return "2:"+Math.floor(s[0]/2)+":"+Math.min(...s.map(j=>Math.abs(d[j])));return d.map(x=>x*Math.sign(d[s[0]])).join(",")}
 let results=[],witnesses=[],tot=0;
 for(let ps of pools){let b=ps.length/2,q=3,P=ps.reduce((a,x)=>a*BigInt(x),1n),[A,B]=words(b,q),n=A.length, generic=((6*q-3)**b-(-(2*q-1))**b)/4-b*q+1;
 let edgeS=A.map(a=>B.map(z=>sig(a.map((x,j)=>x-z[j]))));if(new Set(edgeS.flat()).size!==generic)throw Error("signature");
 let hist={},pinA=0,pinB=0,exception=0,min=Infinity,example=null,caseCount=b===2?512:128;
 for(let code=0;code<caseCount;code++){
   let phases=[0], flips=[0];
   if(b===2){for(let j=1;j<2*b;j++){phases.push((code>>((j-1)*2))&3);flips.push((code>>(6+j-1))&1)}}
   else {let x=BigInt(code+1);for(let j=1;j<2*b;j++){x=(1664525n*x+1013904223n)%4294967296n;phases.push(Number((x>>16n)&3n));flips.push(Number((x>>18n)&1n))}}
   let gs=ps.map((p,j)=>flips[j]?conj(gamma(p)):gamma(p)),ws=gs.map((g,j)=>mul(units[phases[j]],gs.reduce((z,h,k)=>mul(z,k===j?conj(h):h),[1n,0n])));
   let pos=w=>w.reduce(([x,y],d,j)=>[x+BigInt(d)*ws[j][0],y+BigInt(d)*ws[j][1]],[0n,0n]);
   let AA=A.map(pos),BB=B.map(pos);if(new Set([...AA,...BB].map(z=>z.join(","))).size!==2*n)throw Error("injectivity");
   let D=new Set(),aMerge=false,bMerge=false,cols=Array.from({length:n},()=>new Map()),g=0n,ma=Infinity,mb=Array(n).fill(0),first=null;
   for(let i=0;i<n;i++){let row=new Map(),m=0;for(let j=0;j<n;j++){let dx=AA[i][0]-BB[j][0],dy=AA[i][1]-BB[j][1],L=dx*dx+dy*dy,s=edgeS[i][j];D.add(L);if(g!==1n)g=gcd(g,L);if(L===P){m++;mb[j]++}
   if(row.has(L)&&row.get(L)[0]!==s){aMerge=true;if(!first)first={color:"A",pin:i,targets:[row.get(L)[1],j],L:String(L),signatures:[row.get(L)[0],s]}}else row.set(L,[s,j]);
   if(cols[j].has(L)&&cols[j].get(L)[0]!==s){bMerge=true;if(!first)first={color:"B",pin:j,targets:[cols[j].get(L)[1],i],L:String(L),signatures:[cols[j].get(L)[0],s]}}else cols[j].set(L,[s,i]);
   }ma=Math.min(ma,m)}
   if(g!==1n||D.size>generic||Math.min(ma,...mb)<b||![...AA,...BB].every(z=>norm(z)<P*P))throw Error("invariant");
   hist[D.size]=(hist[D.size]||0)+1;min=Math.min(min,D.size);if(D.size<generic)exception++;if(aMerge)pinA++;if(bMerge)pinB++;
   if(!example||D.size<example.K){example={code,phases,flips,K:D.size,minA:ma,minB:Math.min(...mb),first}}
   if(first&&witnesses.length<20)witnesses.push({ps,code,phases,flips,...first});
 }
 tot+=caseCount*n*n;results.push({ps,b,q,n,cases:caseCount,generic,min,exception,pinA,pinB,hist,best:example});
 }
 return {results,witnesses,edges:tot};
}
console.log(JSON.stringify(run(),null,2));
