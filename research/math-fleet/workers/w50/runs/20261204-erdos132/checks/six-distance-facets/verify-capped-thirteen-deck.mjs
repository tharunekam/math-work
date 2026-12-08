import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function inspect(source) {
  function catalogue(n) {
    const start=source.indexOf("def words"+n+" : List String := [");
    assert(start>=0);
    return [...source.slice(start,source.indexOf("]",start)).matchAll(/"([0-5]+)"/g)]
      .map(m=>[...m[1]].map(Number));
  }
  const hues=[0,1,2,3,4,5], words=catalogue(12);
  const histogram=word=>hues.map(c=>word.filter(x=>x===c).length);
  const fullKey=row=>[...row].sort((a,b)=>a-b).join(",");
  const extremeKey=row=>Math.min(...row)+","+Math.max(...row);
  const winners=[];
  const observations=[];
  for (const signature of [fullKey,extremeKey]) {
    const allowed=new Set(words.map(w=>signature(histogram(w))));
    const counts={vectors:0,capped:0,individual:0,capacities:0};
    const found=[];
    words.forEach((word,base) => {
      const original=histogram(word);
      const incidence=Array.from({length:12},()=>hues.map(()=>0));
      let cursor=0;
      for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){
        const c=word[cursor++];incidence[i][c]++;incidence[j][c]++;
      }
      if(signature===fullKey && Math.max(...original)<=15) {
        observations.push({base,counts:original,max_vertex_degree:Math.max(...incidence.flat())});
      }
      function compositions(prefix,left){
        if(prefix.length<5){
          for(let t=0;t<=left;t++)compositions([...prefix,t],left-t);
          return;
        }
        counts.vectors++;
        const inc=[...prefix,left], global=original.map((x,c)=>x+inc[c]);
        if(Math.max(...global)>15)return;
        counts.capped++;
        const choices=incidence.map(row=>hues.filter(c=>inc[c]>0 &&
          allowed.has(signature(global.map((x,j)=>x-row[j]-Number(c===j))))));
        if(choices.some(o=>o.length===0))return;
        counts.individual++;
        const impossible=hues.some(c=>choices.filter(o=>o.includes(c)).length<inc[c] ||
          choices.filter(o=>o.length===1&&o[0]===c).length>inc[c]);
        if(impossible)return;
        counts.capacities++;
        assert(choices.every(o=>o.length===1));
        const star=choices.flat();
        assert.deepEqual(histogram(star),inc);
        const lex=[];let index=0;
        for(let i=0;i<12;i++){
          for(let j=i+1;j<12;j++)lex.push(word[index++]);
          lex.push(star[i]);
        }
        assert.deepEqual(lex,catalogue(13)[2]);
        found.push({base,star:star.join(""),global,whole_word:lex.join("")});
      }
      compositions([],12);
    });
    assert.deepEqual(counts,{vectors:92820,capped:4484,individual:13,capacities:1});
    assert.equal(found.length,1);
    winners.push({projection:signature===fullKey?"full sorted frequencies":"minimum and maximum",counts,winner:found[0]});
  }
  assert.deepEqual(winners[0].winner,winners[1].winner);
  assert.deepEqual(observations.map(o=>[o.base,o.max_vertex_degree]),[[12,2],[13,2],[14,11]]);
  return {source_git_blob:"62de72515a5fee71d15c97d18b82cf06be9b14d4",capped_lower_words:observations,runs:winners};
}

const source=readFileSync(process.argv[2]);
assert.equal(createHash("sha1").update("blob "+source.length+"\0").update(source).digest("hex"),
  "62de72515a5fee71d15c97d18b82cf06be9b14d4");
console.log(JSON.stringify(inspect(source.toString("utf8")),null,2));
