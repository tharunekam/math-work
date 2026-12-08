"""Create public-module variants, preserving every declaration body and type."""
import re

def public_source(text):
    if text.startswith('module\n'):
        return text
    imports = re.findall(r'^import ([.\w]+)\s*$',text,re.M)
    rest=re.sub(r'^import ([.\w]+)\s*$','',text,flags=re.M).lstrip()
    header='module\n\n'+''.join('public import '+i+'\n' for i in imports)
    if not rest:
        return header
    return header+'import Init.RCases\n\n@[expose] public section\n'+rest
