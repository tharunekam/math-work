// Recheck the single-seed period-32 prefix and each phase's two rightmost markers.
function certified_gap_window(width,start,period){
 const M=(1n<<BigInt(width))-1n, next=x=>((x<<2n)^((x<<1n)|x))&M;
 let x=1n;for(let t=0;t<start;t++)x=next(x);
 const initial=x; const phases=[];
 for(let t=0;t<period;t++){
  const marks=[];for(let i=width-3;i>=0&&marks.length<2;i--)if(!((x>>BigInt(i))&1n)&&((x>>BigInt(i+2))&1n))marks.push(i);
  if(marks.length<2)throw Error('missing double mark');
  phases.push({phase:t,right:marks[0],second_right:marks[1],suffix_hex:(x>>BigInt(width-64)).toString(16).padStart(16,'0')});
  x=next(x);
 }
 if(x!==initial)throw Error('prefix was not on its claimed cycle');
 return {width,start,period,white_saving:Math.min(...phases.map(s=>s.second_right)),black_saving:Math.min(...phases.map(s=>s.right)),phases};
}
console.log(JSON.stringify(certified_gap_window(87868,117324,32),null,2));
