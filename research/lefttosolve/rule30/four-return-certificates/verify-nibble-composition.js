'use strict';

// A forcing digit 0,1,2 prescribes the incoming bits 00,01,11.
function clockWord(width,word,initial) {
  let cell=Array.from({length:width},(_,j)=>(initial>>j)&1);
  let outgoing=0,place=1;
  for(let t=0;t<8;t++) {
    const w=word%3;word=Math.floor(word/3);
    outgoing+=place*(cell[width-1]?2:cell[width-2]);place*=3;
    const next=cell.map((bit,j)=>{
      if(j===0)return bit^(w===0?0:1);
      if(j===1)return bit^(cell[0]|(w===2?1:0));
      return bit^(cell[j-1]|cell[j-2]);
    });
    cell=next;
  }
  const final=cell.reduce((value,bit,j)=>value+(bit<<j),0);
  return[outgoing,final];
}

function verifyOperators(transferTable) {
  const words=new Set;
  for(let w=0;w<3**8;w++)for(let v=0;v<16;v++)words.add(clockWord(4,w,v)[0]);
  const alphabet=[...words].sort((a,b)=>a-b), ids=new Map(alphabet.map((w,j)=>[w,j]));
  if(alphabet.length!==662)throw Error('unexpected incoming alphabet');
  const env=transferTable.environment([0]), images=new Uint8Array(32768*16);
  for(let f=0;f<32768;f++){
    for(let x=0;x<16;x++){
      let image=0;
      for(let j=0;j<4;j++){
        const prefix=x%(2**j),flip=(f>>((2**j-1)+prefix))&1;
        image+=(((x>>j)&1)^flip)<<j;
      }
      images[16*f+x]=image;
    }
  }
  let wordTransfers=0,symbolicStates=0;
  for(let id=0;id<alphabet.length;id++){
    const w=alphabet[id],g=new Uint8Array(16);
    for(const width of [4,8])for(let v=0;v<2**width;v++){
      const [out,final]=clockWord(width,w,v);
      if(width===4)g[v]=final;
      const stored=width===4?env.small[id*16+v]:env.wide[id*256+v];
      const encoded=ids.get(out)*(width===4?128:256)+final;
      if(stored!==encoded)throw Error('direct cell mismatch '+[width,id,v]);
      wordTransfers++;
    }
    for(let f=0;f<32768;f++){
      const updated=env.compose[id*128+(f&127)]^(f&32640);
      for(let x=0;x<16;x++){
        if(images[16*updated+x]!==g[images[16*f+x]])throw Error('composed map '+[id,f,x]);
        symbolicStates++;
      }
    }
  }
  return{ticks_per_block:8,admissible_incoming_words:alphabet.length,triangular_maps:32768,initial_nibbles:16,physical_word_transfers:wordTransfers,symbolic_compositions:alphabet.length*32768,symbolic_truth_table_entries:symbolicStates};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verifyOperators(require('./front-transfer-table.js')),null,2));
