"""Check the saved witnesses with 20 individual Boolean cell updates."""
import json
from pathlib import Path


def replay(cert):
    width=cert['width']
    base=cert['base']
    word=cert['wall']
    ticks=cert['ticks']
    offset=cert['witness_tick']
    assert width==20 and base<2**width and ticks%len(word)==0
    assert 0<=offset<ticks and word[offset%len(word)]=='0'
    observed=[]
    for tape in cert['external_words']:
        assert len(tape)==ticks and set(tape)<=set('01')
        init=[(base>>j)&1 for j in range(width)]
        cells=init.copy()
        for i,external in enumerate(tape):
            if i==offset: observed.append(cells[0])
            row=[int(word[i%len(word)]),*cells,int(external)]
            cells=[row[j]^(row[j+1]|row[j+2]) for j in range(width)]
        assert cells==init
    assert observed==[0,1]


if __name__=='__main__':
    certs=json.loads(Path(__file__).with_name('loops20.json').read_text())
    assert [z['wall'] for z in certs]==['11011'+'0'*8,'10011'+'0'*8+'11011'+'0'*8]
    for cert in certs:
        replay(cert)
        print('verified',cert['wall'],cert['ticks'],cert['witness_tick'],cert['base'])
