import {readFileSync} from 'node:fs';

const catalogue = readFileSync(new URL('../models.tsv', import.meta.url), 'utf8').trim().split('\n');
const words = catalogue.map(line => line.split(' ')).filter(([,kind,n]) => kind==='K' && n==='9')
  .map(([, , , word]) => word);
if (words.length !== 4) throw new Error('Expected four checked nine-site words');

function deletionCards(word, model) {
  let index = 0;
  const matrix = Array.from({length:9}, () => Array(9).fill(-1));
  for (let x=0; x<9; x++) for (let y=x+1; y<9; y++) {
    matrix[x][y] = matrix[y][x] = Number(word[index++]);
  }
  return matrix.map((_, removed) => {
    const sites = matrix.map((_,i) => i).filter(i => i!==removed);
    return {model, removed, edge: sites.map(x => sites.map(y => matrix[x][y])),
      star: sites.map(x => matrix[x][removed])};
  });
}

function possibleStars(root, candidates) {
  const stars = new Set();
  let maps = 0;
  for (const candidate of candidates) {
    const sites = [];
    const used = new Set();
    function visit(colours, inverse) {
      const i = sites.length;
      if (i===8) {
        maps++;
        stars.add(sites.map(v => colours[candidate.star[v]]).join(''));
        return;
      }
      for (let v=0; v<8; v++) {
        if (used.has(v)) continue;
        const forward = colours.slice(), backward = inverse.slice();
        let agrees = true;
        for (let j=0; j<i; j++) {
          const c = candidate.edge[v][sites[j]], d = root.edge[i][j];
          if ((forward[c]!==-1 && forward[c]!==d) || (backward[d]!==-1 && backward[d]!==c)) {
            agrees = false;
            break;
          }
          forward[c]=d;
          backward[d]=c;
        }
        if (!agrees) continue;
        sites.push(v);
        used.add(v);
        visit(forward, backward);
        used.delete(v);
        sites.pop();
      }
    }
    visit(Array(4).fill(-1), Array(4).fill(-1));
  }
  const result = [...stars].sort();
  if (result.some(word => !/^[0-3]{8}$/.test(word))) throw new Error('Unused root colour');
  return {model:root.model, removed:root.removed, maps, stars:result};
}

const cards = words.flatMap(deletionCards);
const results = cards.map(root => possibleStars(root,cards));
if (results.some(row => row.stars.length<1 || row.stars.length>2)) throw new Error('Star bound failed');
console.log(JSON.stringify(results,null,2));
