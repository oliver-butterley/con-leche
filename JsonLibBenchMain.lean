module

public import JsonLibBench

@[expose] public section

def main (args : List String) : IO UInt32 := JsonLibBench.runArgs args
