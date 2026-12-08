import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {rationalExtensions} from '../../eleven-core/extend_finite_spectrum_roots.mjs';

const here = new URL('.', import.meta.url);
const read = name => readFileSync(new URL(name, here), 'utf8');
const pairs = n => Array.from({length:n}, (_,i) =>
  Array.from({length:n-i-1}, (_,j) => [i,i+j+1])).flat();
function* choices(values, count) {
  if (!count) { yield []; return; }
  for (let i=0; i+count<=values.length; i++) {
    for (const rest of choices(values.slice(i+1), count-1)) yield [values[i], ...rest];
  }
}

export function checkCapped(scans, radiusGroups) {
  return scans.map(scan => {
    const {id,root} = scan, group = radiusGroups.find(row => row.id === id);
    assert.equal(root,group.root);
    const n=group.n, missing=11-n, accepted=new Map(scan.accepted.map(p => [p.word,p]));
    let candidates=0, incompatible=0;
    const feasible=[];
    for (const item of group.groups) for (const sites of choices(item.stars,missing)) {
      candidates++;
      // Every group large enough to contribute is rational. In these rows
      // all operations below use BigInt, including denominator comparisons.
      assert.equal(scan.modulus.length,1);
      assert.equal(item.length[0].length,1);
      const pal=scan.palette.map(v => BigInt(v[0]));
      const core=Array.from({length:n}, () => Array(n).fill(0n));
      pairs(n).forEach(([i,j],t) => {core[i][j]=core[j][i]=pal[+root[t]];});
      const sq=x=>x*x;
      let base;
      for (const [b,c] of pairs(n)) {
        const a=0, A=core[a][b], C=core[a][c], T=A+C-core[b][c], G=4n*A*C-T*T;
        if (G>0n) {base={a,b,c,A,C,T,G}; break;}
      }
      assert.ok(base);
      const {a,b,c,A,C,T,G}=base;
      const D=item.length.map(v=>BigInt(v[0]));
      const spokes=sites.map(word=>{
        const row=accepted.get(word);
        assert.ok(row);
        const f=BigInt(row.denominator[0]), V=row.numer.map(v=>BigInt(v[0]));
        assert.ok(f>0n);
        for(let i=0;i<n;i++) {
          const tag=+word[i];
          assert.ok(tag===4 ? V[i]*D[1]===D[0]*f : V[i]===pal[tag]*f);
        }
        return {f,U:A*f+V[a]-V[b],V:C*f+V[a]-V[c]};
      });
      const labels=pairs(missing).map(([i,j])=>{
        const p=spokes[i],q=spokes[j],u=p.U*q.f-q.U*p.f,v=p.V*q.f-q.V*p.f;
        const numerator=C*u*u-T*u*v+A*v*v, denominator=G*sq(p.f*q.f);
        const old=pal.findIndex(x=>x*denominator===numerator);
        return old>=0 ? old : numerator*D[1]===D[0]*denominator ? 4 : -1;
      });
      if (labels.includes(-1)) {incompatible++; continue;}
      const all=root+sites.join('')+labels.join('');
      assert.equal(all.length,55);
      const histogram=[0,1,2,3,4].map(c=>[...all].filter(v=>+v===c).length);
      assert.ok(Math.max(...histogram)>13);
      feasible.push({sites,pairs:labels,histogram});
    }
    return {id,n,candidates,incompatible,feasible};
  });
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const rows=read('../../models.tsv').trim().split(/\r?\n/).map(l=>l.split(/\s+/));
  const fields=JSON.parse(read('../../eleven-core/exact-projective-fields.json'))
    .filter(row=>row.id>=5471&&row.id<=5524&&row.k===4&&row.fields)
    .flatMap(row=>row.fields.map((f,index)=>({id:row.id,index,...f})));
  const scans=rationalExtensions(rows,fields);
  const groups=JSON.parse(read('../../eleven-core/field-star-radius-groups.json'));
  const result=checkCapped(scans,groups);
  assert.equal(result.length,52);
  assert.deepEqual(result,JSON.parse(read('capped-eleven.json')));
  console.log(JSON.stringify(result,null,2));
}
