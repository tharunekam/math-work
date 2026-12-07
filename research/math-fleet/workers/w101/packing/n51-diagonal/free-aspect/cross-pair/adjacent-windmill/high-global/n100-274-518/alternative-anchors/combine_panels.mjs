function combinedPool(rectangles,squareMasks,jandhyala,original) {
  const catalogue=new Map();
  function add(a,b,mask,source){const k=a+'/'+b+'/'+mask;if(!catalogue.has(k))catalogue.set(k,[a,b,mask,source]);}
  for(const r of rectangles)add(...r);
  for(let k=1;k<=100;k++){add(k,k+1,(1n<<BigInt(k-1)).toString(16),['one',k]);if(k<100)add(k+1,2*(k+1),(3n<<BigInt(k-1)).toString(16),['pair',k]);}
  for(let i=0;i<original.length;i++)add(...original[i].slice(0,3),['518',i]);
  for(const m of squareMasks){const z=BigInt('0x'+m);let area=0,k=1;for(let v=z;v;v>>=1n,k++)if(v&1n)area+=k*(k+1);
    const side=Math.sqrt(area);if(!Number.isInteger(side))throw Error('Invalid square area');add(side,side,m,['square',m]);}
  for(const [a,b,m,ref] of jandhyala)add(a,b,m,['jandhyala',...ref]);
  return [...catalogue.values()].map(row=>[BigInt('0x'+row[2]),row]);
}
export {combinedPool};
