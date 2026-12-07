/** Enumerate the stated pair construction and test every pair on actual witnesses. */
function census(maxLength) {
  const core = [0,1,3,7,8];
  const squares = new Set(Array.from({length:16}, (_,i)=>(i+1)*(i+1)%17));
  const red = (a,b)=>squares.has((a-b+17)%17);
  const outside = Array.from({length:17}, (_,i)=>i).filter(i=>!core.includes(i));
  const rows = [];
  for (const a of core) for (const b of core) if (a<b)
    rows.push(outside.filter(x=>red(a,x)===red(a,b)&&red(b,x)===red(a,b)));
  const mask = new Map(outside.map(x=>[x,rows.reduce((b,r,i)=>b|(r.includes(x)?1<<i:0),0)]));
  const representatives = [9,6,10,12,4,5,15];
  const data = [];
  let previous = 1, current = 4;
  for (let s=0;s<=maxLength;s++) {
    const words = [], letters = new Uint8Array(s), pending = [];
    function emit(j) {
      if(j===pending.length) {
        words.push(Uint16Array.from(letters,x=>mask.get(representatives[x])));
      } else if (j+1===pending.length) {
        for(const a of [0,2]) { letters[pending[j]]=a; emit(j+1); }
      } else {
        for(let a=0;a<5;a++) {
          letters[pending[j]]=a; letters[pending[j+1]]=2*a%5; emit(j+2);
        }
      }
    }
    function pattern(i) {
      if(i===s) { emit(0); return; }
      pending.push(i); pattern(i+1); pending.pop();
      letters[i]=5; pattern(i+1); letters[i]=6; pattern(i+1);
    }
    pattern(0);
    let pairs=0;
    for(let i=1;i<words.length;i++) for(let j=0;j<i;j++) {
      const x=words[i],y=words[j]; let d=0;
      while(d<s&&(x[d]&y[d])) d++;
      if(d===s) throw Error("Unseparated words "+i+" "+j+" at dimension "+s);
      pairs++;
    }
    const expected = s===0 ? previous : s===1 ? current : 4*current+previous;
    if (s>=2) { previous=current;current=expected; }
    if(words.length!==expected) throw Error("recurrence mismatch");
    data.push({length:s,constructed_words:words.length,actual_outsider_pairs_checked:pairs,
      conflicting_pairs:0});
  }
  return {core, outside, actual_witness_sets:rows, representatives, data};
}
if(typeof process!=="undefined" && process.argv[1]) {
  process.stdout.write(JSON.stringify(census(6),null,2)+"\n");
}
