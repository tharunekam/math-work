import {readFileSync} from 'node:fs';

function checkGapObstructions(first,second){
  const cases=[[2,first,0],[3,first,10],[5,first,1],[11,first,15],[13,second,34],[17,second,14]];
  return cases.map(([prime,rows,hole])=>{
    const allowed=rows.filter(([,,period])=>period%prime!==0);
    if(allowed.some(([,residue,period])=>hole%period===residue))throw Error('covered hole for '+prime);
    return {prime,table:rows===first?'first':'second',hole,rows:rows.length,remainingRows:allowed.length};
  });
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
console.log(JSON.stringify(checkGapObstructions(read('compact-classes.json'),read('seventh-pair-classes.json')),null,2));
