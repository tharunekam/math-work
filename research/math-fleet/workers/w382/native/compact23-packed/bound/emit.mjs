/** Return both an ordinary multi-module check and its self-contained single-file equivalent. */
export function rightSources(core,prefix,reader,book,records,compactRight,prefixTerm,blockSize=24) {
  const name='FourTermInterval.Portable23',close='\nend '+name+'\n',blocks=[],parts=[],modules={};
  const tables='private def geometry : Prefix := '+prefixTerm(book.geometry)+'\n\nprivate def weights : Prefix := '+prefixTerm(book.weights)+'\n\nprivate def denominators : List Nat := ['+book.denominators.join(',')+']\n\n';
  const prelude=core+prefix+tables+reader;
  const options='set_option maxHeartbeats 0\nset_option maxRecDepth 131072\n\n';
  let source=prelude;
  modules.PortableAffineCore=prelude+'#print axioms bank_sound\n#print axioms accepted\n'+close;
  const heads=[];
  for(let offset=0;offset<records.length;offset+=blockSize){
    const rows=records.slice(offset,offset+blockSize),b=compactRight(rows),id=String(parts.length).padStart(3,'0'),
      n='rows'+id,proof='checked'+id,module='PortableAffine'+id;
    const body='def '+n+' := decode '+b.rows+' 0 (bitStream "'+b.data+'")\n'+
      'theorem '+proof+' : Family '+n+' := family_of_check (by decide +kernel)\n';
    source+=body+'\n';heads.push([n,proof]);parts.push(module);blocks.push(b);
    modules[module]='import PortableAffineCore\n\nnamespace '+name+'\n'+options+body+'#print axioms '+proof+'\n'+close;
  }
  // A balanced append tree keeps reductions and membership proofs shallow.
  let level=heads,joined='',n=0;
  while(level.length>1){
    const next=[];
    for(let j=0;j<level.length;j+=2){
      if(j+1===level.length){next.push(level[j]);continue;}
      const [x,hx]=level[j],[y,hy]=level[j+1],rows='part'+n,h='safe'+n;n++;
      joined+='private def '+rows+' := '+x+' ++ '+y+'\nprivate theorem '+h+' : Family '+rows+' := join '+hx+' '+hy+'\n';
      next.push([rows,h]);
    }
    level=next;
  }
  const [all,safe]=level[0];
  joined+='\ndef catalogue := '+all+'\ntheorem all_continuations : Family catalogue := '+safe+'\n'+
    'theorem catalogue_size : catalogue.length = '+records.length+' := by decide +kernel\n'+
    'theorem opposite_of_member {w : Nat} (member : w ∈ catalogue.map Prod.fst) : Continuation w := by\n'+
    '  obtain ⟨r, hr, eq⟩ := List.mem_map.mp member\n  exact eq ▸ all_continuations r hr\n'+
    '#print axioms all_continuations\n#print axioms catalogue_size\n#print axioms opposite_of_member\n';
  modules.PortableAffineComplete=parts.map(n=>'import '+n).join('\n')+'\n\nnamespace '+name+'\n'+options+joined+close;
  source+=joined+close;return {source,modules,parts,blocks};
}
