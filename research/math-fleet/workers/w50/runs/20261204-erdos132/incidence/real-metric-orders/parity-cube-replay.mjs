const cube=[0,1,2,3,4,5,6,7],directions=[1,2,4];
let surplus=0;
for(let mask=0;mask<256;mask++){
  const V=cube.filter(x=>(mask>>x)&1);
  const edges=V.flatMap(x=>V.filter(y=>x<y&&directions.includes(x^y)).map(y=>[x,y]));
  const squares=[];
  for(const i of directions)for(const j of directions)if(i<j){
    for(const a of cube)if(!(a&i)&&!(a&j)){
      const S=[a,a^i,a^j,a^i^j];if(S.every(v=>V.includes(v)))squares.push(S);
    }
  }
  if(edges.length<=V.length)continue;
  surplus++;
  if(!squares.some((s,k)=>squares.slice(0,k).some(t=>s.filter(v=>t.includes(v)).length===2)))throw Error('edge surplus');
}
console.log(JSON.stringify({subsets:256,surplus,exceptions:0}));
