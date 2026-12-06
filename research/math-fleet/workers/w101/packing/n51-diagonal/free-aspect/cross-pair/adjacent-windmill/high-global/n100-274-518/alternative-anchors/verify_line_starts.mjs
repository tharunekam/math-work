/** Independent direct enumeration of the six possible length/side choices per item.
 * Physical replay also fixes all orientations to those of the supplied placement.
 */
export function verifyStarts(supportedAxisStarts,lineStartFactory,boards) {
  let state=0x7612abc4,checks=0,positive=0,negative=0,placementAxes=0;
  const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
  for(let trial=0;trial<1800;trial++){
    const n=2+rand(6),side=4+rand(19),omitted=rand(n);
    const ls=Array.from({length:n},()=>[...new Set([1+rand(8),1+rand(8)])]);
    for(const width of ls[omitted]){
      let exact=0n;
      function go(i,left,right){
        if(left+right>side-width)return;
        if(i===n){if(left+right===side-width)exact|=1n<<BigInt(left);return;}
        go(i+1,left,right);
        if(i!==omitted)for(const k of ls[i]){go(i+1,left+k,right);go(i+1,left,right+k);}
      }
      go(0,0,0);
      const got=supportedAxisStarts(side,ls,omitted,width);
      if(got!==exact)throw Error('inexact two-sided line dynamic program');
      checks++;if(exact)positive++;else negative++;
    }
  }
  for(const {side,tiles} of boards){
    const boxes=tiles.map(([k,x,y,w,h])=>[k,Math.min(w,h),Math.max(w,h)]);
    for(const fixed of [false,true]){
      const dirs=tiles.map(([k,x,y,w,h])=>fixed||w===h?[[w,h]]:[[w,h],[h,w]]);
      const test=lineStartFactory(side,boxes,dirs);
      for(let i=0;i<tiles.length;i++){
        const [k,x,y,w,h]=tiles[i];
        if(!test.permits(0,i,w,x)||!test.permits(1,i,h,y))throw Error('physical coordinate rejected');
        placementAxes+=2;
      }
    }
  }
  return {randomExamples:1800,checks,positive,negative,boards:boards.length,placementAxes};
}
