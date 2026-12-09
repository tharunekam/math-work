/** Independently replay the six chord-cover decision trees in the Lean source. */
import { readFileSync } from 'node:fs';

function replayTwelveTrees(source) {
  const chords = [];
  for (let a=0; a<12; a++) for (let b=a+1; b<12; b++) chords.push([a,b]);
  const expected = chords.map(x=>'('+x.join(',')+')').join(',');
  if (!source.includes('#['+expected+']')) throw Error('The chord indexing differs from the compiler source.');
  const opposite = [5,16,26,35,43,50];
  if (!source.includes('#['+opposite.join(',')+']')) throw Error('The opposite-chord array differs.');
  function compatible([a,b],[c,d]) {
    return [a,b].includes(c) || [a,b].includes(d) || (a<c && c<b)!==(a<d && d<b);
  }
  const results = [];
  for (let i=0; i<6; i++) {
    const line = source.split('private def cut'+i+' : Tree :=\n')[1].split('\n')[0].trim();
    const tokens = line.match(/\(|\)|\.(?:branch|half|vertex)|\d+/g);
    if (tokens.join('')!==line.replace(/\s/g,'')) throw Error('Unexpected token.');
    let at=0;
    const stats={omitted_opposite:chords[opposite[i]],chord_splits:0,isolated_vertex_leaves:0,independent_seven_leaves:0,maximum_depth:0};
    function check(candidates,depth) {
      stats.maximum_depth=Math.max(stats.maximum_depth,depth);
      if(tokens[at++]!=='(') throw Error('Expected constructor.');
      const tag=tokens[at++], k=Number(tokens[at++]);
      if(tag==='.branch') {
        if(k<0 || k>=66) throw Error('bad chord');
        stats.chord_splits++;
        check(candidates.filter(j=>j!==k),depth+1);
        check(candidates.filter(j=>compatible(chords[j],chords[k])),depth+1);
      } else if(tag==='.vertex') {
        stats.isolated_vertex_leaves++;
        if(k<0 || k>=12 || candidates.some(j=>chords[j].includes(k))) throw Error('not isolated');
      } else if(tag==='.half') {
        stats.independent_seven_leaves++;
        const set=Array.from({length:12},(_,v)=>v).filter(v=>(k>>v)&1);
        if(set.length!==7 || candidates.some(j=>chords[j].every(v=>set.includes(v)))) throw Error('not independent');
      } else throw Error('Unknown constructor '+tag);
      if(tokens[at++]!==')') throw Error('Expected closing parenthesis.');
    }
    const [a,b]=chords[opposite[i]];
    if(a!==i || b!==i+6) throw Error('wrong diameter');
    check(chords.map((_,i)=>i).filter(j=>j!==opposite[i]),0);
    if(at!==tokens.length) throw Error('Trailing data.');
    results.push(stats);
  }
  return results;
}

const source = readFileSync(new URL('./EvenDiameterTwelve.lean', import.meta.url), 'utf8');
console.log(JSON.stringify(replayTwelveTrees(source), null, 2));
