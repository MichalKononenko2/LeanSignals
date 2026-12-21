{
  description = "Lean 4 signals library";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    lean4-nix = {
      url = "github:lenianiva/lean4-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = inputs @ {
    nixpkgs,
    flake-parts,
    lean4-nix,
    ...
  }:
    flake-parts.lib.mkFlake {inherit inputs;} {
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-darwin"
        "x86_64-linux"
      ];

      perSystem = {
        system,
        pkgs,
        ...
      }: let
        lake2nix = pkgs.callPackage lean4-nix.lake {};
      in {
        _module.args.pkgs = import nixpkgs {
          inherit system;
          overlays = [(lean4-nix.readToolchainFile ./lean-toolchain)];
          config.allowUnfree = true;
        };

        packages.default = lake2nix.mkPackage {
          name = "leansignals";
          src = ./.;
          depOverride = {
            proofwidgets = {
              # ProofWidgets' widget build writes a hash file into the source tree.
              # In Nix builds sources are read-only symlinks, so make them writable.
              postConfigure = ''
                chmod -R u+w .
              '';
              buildPhase = ''
                runHook preBuild
                lake build proofwidgets
                lake build ProofWidgets:shared
                lake build ProofWidgets:static
                runHook postBuild
              '';
            };
          };
        };

        devShells.default = pkgs.mkShell {
          packages = with pkgs; [
            lean.lean-all
            elan
            git
            curl
            deadnix
            nixd
            statix
            treefmt
          ];
        };
      };
    };
}

