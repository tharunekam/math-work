function finiteDifferenceEight(){
 const f=[0,1];while(f.at(-1)<1000000)f.push(f.at(-1)+f.at(-2));
 const S=new Map;for(let i=2;i<=20;i++)for(let j=2;j<=10;j++){
   const v=f[i]+f[j]**2;if(v%2===1){if(!S.has(v))S.set(v,[]);S.get(v).push([i,j])}}
 let checked=[],exceptions=[];for(const [x,left]of S){if(!S.has(x+8))continue;
 const streams=[f.includes(x-1),f.some(t=>x===5+t*t),f.some(t=>x===13+t*t),f.some(t=>x===t*t)];
 checked.push([x,x+8,left,S.get(x+8),streams]);if(!streams.some(Boolean))exceptions.push(x)}
 exceptions.sort((a,b)=>a-b);if(exceptions.join()!=="27,59,85")throw Error("exception list");
 return {checked_pairs:checked.length,checked,exceptions}
}
console.log(JSON.stringify(finiteDifferenceEight(),null,2));
