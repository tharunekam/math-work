function experiment() {
 const prod=xs=>xs.reduce((a,b)=>a*b,1n);
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
 const pts=ms=>{const q=prod(ms),ws=ms.map(m=>q/m);let a=[[0n,0n,0]],p=[];for(const w of ws)a=a.flatMap(([x,y,s])=>[[x,y,s],[x+w,y,s^1],[x,y+w,s^1],[x+w,y+w,s]]);return [a.filter(x=>x[2]===0),a.filter(x=>x[2]===1),ws,q]};
 function run(blocks,full=true){
 const ms=blocks.map(b=>prod(b.map(BigInt))),r=ms.length,[A,B,ws,Q]=pts(ms),D=new Set(),S=new Set();
 const support=d=>ms.map(m=>d%m===0n?"0":"1").join("");
 let g=0n,checks=0, minPin=A.length, maxPin=0;
 for(const [x,y] of A){const pin=new Set();for(const [u,v] of B){const d=(x-u)**2n+(y-v)**2n; if(!d)throw Error("disjointness");D.add(d);pin.add(d);g=gcd(g,d);checks++;}minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size);}
 for(const d of D)S.add(support(d));
 const sep=ms.every((m,i)=>m>4n&&(i===0||m>4n*ms.slice(0,i).reduce((a,x)=>a+prod(ms.slice(0,i))/x,0n)));
 const predicted=(9**r-1+2*3**r-2*(-1)**r)/16;
 if(sep&&D.size!==predicted)throw Error("separation formula");
 if(g!==1n||S.size!==2**r-1)throw Error("gcd or support");
 return {blocks,n:A.length,K:D.size,predicted,support:S.size,gcd:g.toString(),minPin,maxPin,checks,separated:sep,coordinateWidth:ws.reduce((a,b)=>a+b,0n).toString(),period:Q.toString()};
 }
 let blocks=[],ms=[],start=101,results=[];
 for(let r=1;r<=5;r++){
  let threshold=4n*ms.reduce((a,x)=>a+prod(ms)/x,0n),block=[],m=1n;
  for(let p=start;p<start+1000000;p++){if(p%4===1&&prime(p)){block.push(p);m*=BigInt(p);if(m>threshold&&block.length>=2){start=p*10;break;}}}
  if(m<=threshold||block.length<2)throw Error("block generation");
  blocks.push(block);ms.push(m);results.push(run(blocks.map(b=>b.slice())));
 }
 const dense=[5,13,17,29,37];
 for(let r=2;r<=5;r++)results.push(run(dense.slice(0,r).map(x=>[x])));
 for(const b of [[5,17,29],[13,37,61],[17,29,41],[5,13,17,29],[5,17,29,41],[5,17,29,41,53]])results.push(run(b.map(x=>[x])));
 const ps=[];for(let p=5;ps.length<12;p++)if(p%4===1&&prime(p))ps.push(p);
 let census=[],total=0;
 for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++)for(let k=j+1;k<ps.length;k++){
   let x=run([[ps[i]],[ps[j]],[ps[k]]]);total+=x.checks;if(x.K<x.predicted)census.push(x);
 }
 return {results,census,triples:220,censusEdges:total};
}
console.log(JSON.stringify(experiment(),null,2));
